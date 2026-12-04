use std::process::{Command, Output};

fn evmdec(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_evmdec"))
        .args(args)
        .output()
        .expect("the binary runs")
}

fn printed_file_does_what_the_code_does(name: &str) {
    compared(name, &[]);
}

/* Code built before 0.5 takes a call whose data stops short of its arguments, which no
file built now does. It is held to the calls a caller would make. */
fn printed_file_does_what_old_code_does(name: &str) {
    compared(name, &["--loose"]);
}

fn compared(name: &str, how: &[&str]) {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../testdata/logic/min");
    let code = format!("{dir}/{name}.hex");
    let printed = evmdec(&["decompile", &code]);
    assert!(
        printed.status.success(),
        "{}",
        String::from_utf8_lossy(&printed.stderr)
    );
    let file = std::env::temp_dir().join(format!("evmdec-logic-{}-{name}.sol", std::process::id()));
    std::fs::write(&file, &printed.stdout).expect("a temporary file can be written");
    let mut asked = vec!["check"];
    asked.extend(how);
    let path = file.to_str().expect("the temporary path is UTF-8");
    asked.extend([code.as_str(), path]);
    let compared = evmdec(&asked);
    let _ = std::fs::remove_file(&file);
    assert!(
        compared.status.success(),
        "{}{}\n{}",
        String::from_utf8_lossy(&compared.stdout),
        String::from_utf8_lossy(&compared.stderr),
        String::from_utf8_lossy(&printed.stdout)
    );
}

#[test]
fn an_argument_that_is_cast_is_still_a_whole_word() {
    printed_file_does_what_the_code_does("Trunc");
}

#[test]
fn an_unchecked_result_wraps_where_a_checked_operation_uses_it() {
    printed_file_does_what_the_code_does("Wrap");
}

#[test]
fn a_narrow_sum_reverts_at_the_limit_of_its_own_type() {
    printed_file_does_what_the_code_does("NarrowSum");
}

#[test]
fn a_signed_sum_reverts_where_the_signed_result_does_not_fit() {
    printed_file_does_what_the_code_does("SignedSum");
    printed_file_does_what_the_code_does("SignedSumOld");
}

#[test]
fn a_negative_fails_only_for_the_smallest_signed_number() {
    printed_file_does_what_the_code_does("Neg");
}

#[test]
fn a_type_one_use_suggests_does_not_narrow_a_slot_a_key_or_an_argument() {
    printed_file_does_what_the_code_does("Kept");
}

#[test]
fn a_result_a_helper_works_out_is_not_the_zero_it_started_as() {
    printed_file_does_what_the_code_does("Unopt");
}

#[test]
fn a_call_that_names_no_function_does_what_the_fallback_does() {
    printed_file_does_what_old_code_does("Fallback04");
}

#[test]
fn a_value_built_in_memory_is_handed_back_as_it_was_built() {
    printed_file_does_what_old_code_does("MemBuild");
}

#[test]
fn a_function_that_takes_no_ether_still_reads_the_value_sent() {
    printed_file_does_what_the_code_does("Unpaid");
}

#[test]
fn a_function_left_as_code_does_what_the_code_does_beside_one_that_is_text() {
    printed_file_does_what_the_code_does("Coded");
}

#[test]
fn a_list_taken_into_memory_fails_as_a_decoder_into_memory_does() {
    printed_file_does_what_the_code_does("MemList");
}

#[test]
fn a_value_stored_and_then_used_is_the_one_the_slot_now_holds() {
    printed_file_does_what_old_code_does("Reread");
}

#[test]
fn a_step_that_cannot_but_fail_fails_with_its_own_failure() {
    printed_file_does_what_the_code_does("Always");
}

#[test]
fn two_steps_of_one_statement_fail_in_the_order_the_code_reaches_them() {
    printed_file_does_what_the_code_does("Order");
}

#[test]
fn a_selector_kept_as_a_number_and_a_byte_that_is_no_flag_keep_their_values() {
    printed_file_does_what_the_code_does("Tag");
}

#[test]
fn a_helper_that_stores_twice_hands_back_what_it_worked_out_between() {
    printed_file_does_what_the_code_does("Twice");
}

#[test]
fn a_contract_made_from_carried_code_is_the_one_the_code_makes() {
    printed_file_does_what_the_code_does("Spawn");
}

#[test]
fn each_way_a_call_fails_is_told_from_the_others_as_the_code_tells_it() {
    printed_file_does_what_the_code_does("Caught");
}

#[test]
fn memory_named_by_number_holds_what_the_code_put_there() {
    printed_file_does_what_the_code_does("Laid");
}

#[test]
fn a_part_of_a_struct_tested_where_it_is_read_is_not_tested_by_the_header() {
    printed_file_does_what_the_code_does("Lazy");
}
