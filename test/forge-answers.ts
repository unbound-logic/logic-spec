// The answers of the calls of FORGE_CALLS (scripts/check-lines.ts), recorded verbatim, on which the
// tests of the forge settings run: test/check-lines.test.ts compares each setting with them, and
// test/scheduled-alarm.test.ts decides on them.
//
// Read on 2026-12-12 at 19:57 UTC by the job alarm of .github/workflows/scheduled.yml with its own
// GITHUB_TOKEN, in run 49019252969 on the branch forge-settings, whose step "Read the forge settings
// that rules name" printed them. Only current_user_can_bypass depends on who reads, and no setting
// reads it.

import type { ForgeCall } from "../scripts/check-lines.ts";

export const RECORDED: Readonly<Record<ForgeCall, unknown>> = {
  "rules-of-main": [
    {
      "type": "deletion",
      "ruleset_source_type": "Repository",
      "ruleset_source": "unbound-logic/logic-spec",
      "ruleset_id": 28298472
    },
    {
      "type": "non_fast_forward",
      "ruleset_source_type": "Repository",
      "ruleset_source": "unbound-logic/logic-spec",
      "ruleset_id": 28298472
    },
    {
      "type": "pull_request",
      "parameters": {
        "required_approving_review_count": 0,
        "dismiss_stale_reviews_on_push": true,
        "required_reviewers": [],
        "require_code_owner_review": true,
        "dismissal_restriction": {
          "enabled": false,
          "allowed_actors": []
        },
        "require_last_push_approval": false,
        "required_review_thread_resolution": false,
        "require_extra_approval_for_unattributed_changes": true,
        "allowed_merge_methods": [
          "rebase"
        ]
      },
      "ruleset_source_type": "Repository",
      "ruleset_source": "unbound-logic/logic-spec",
      "ruleset_id": 28298472
    },
    {
      "type": "required_status_checks",
      "parameters": {
        "strict_required_status_checks_policy": true,
        "do_not_enforce_on_create": false,
        "required_status_checks": [
          {
            "context": "verify (22)",
            "integration_id": 15368
          },
          {
            "context": "verify (24)",
            "integration_id": 15368
          },
          {
            "context": "mutation gate",
            "integration_id": 15368
          },
          {
            "context": "formal",
            "integration_id": 15368
          }
        ]
      },
      "ruleset_source_type": "Repository",
      "ruleset_source": "unbound-logic/logic-spec",
      "ruleset_id": 28298472
    },
    {
      "type": "required_linear_history",
      "ruleset_source_type": "Repository",
      "ruleset_source": "unbound-logic/logic-spec",
      "ruleset_id": 28298472
    }
  ],
  "release-tags-create": {
    "id": 28298545,
    "name": "release-tags-create",
    "target": "tag",
    "source_type": "Repository",
    "source": "unbound-logic/logic-spec",
    "enforcement": "active",
    "conditions": {
      "ref_name": {
        "exclude": [],
        "include": [
          "refs/tags/v*"
        ]
      }
    },
    "rules": [
      {
        "type": "creation"
      }
    ],
    "node_id": "RRS_lACqUmVwb3NpdG9yec5XoyW9zgGvzTE",
    "created_at": "2026-11-28T16:41:23.062Z",
    "updated_at": "2026-12-12T18:41:18.021Z",
    "current_user_can_bypass": "never",
    "_links": {
      "self": {
        "href": "https://api.github.com/repos/unbound-logic/logic-spec/rulesets/28298545"
      },
      "html": {
        "href": "https://github.com/unbound-logic/logic-spec/rules/28298545"
      }
    }
  },
  "release-tags-immutable": {
    "id": 28298503,
    "name": "release-tags-immutable",
    "target": "tag",
    "source_type": "Repository",
    "source": "unbound-logic/logic-spec",
    "enforcement": "active",
    "conditions": {
      "ref_name": {
        "exclude": [],
        "include": [
          "refs/tags/v*"
        ]
      }
    },
    "rules": [
      {
        "type": "deletion"
      },
      {
        "type": "non_fast_forward"
      },
      {
        "type": "update"
      }
    ],
    "node_id": "RRS_lACqUmVwb3NpdG9yec5XoyW9zgGvzQc",
    "created_at": "2026-11-28T16:40:24.669Z",
    "updated_at": "2026-11-28T16:40:24.709Z",
    "current_user_can_bypass": "never",
    "_links": {
      "self": {
        "href": "https://api.github.com/repos/unbound-logic/logic-spec/rulesets/28298503"
      },
      "html": {
        "href": "https://github.com/unbound-logic/logic-spec/rules/28298503"
      }
    }
  },
};
