"""Deterministic, pure-array terminal-mechanics certificates (Run Queue FP-10/FP-11).

The fixed FanTower ``GATED_PLANT`` records remain unchanged.  FP-11 adds their structural sibling
for finite ordered additive-residual programs; neither surface accepts a model or backend.
"""

from .schema import (
    TERMINAL_SCHEMA_VERSION,
    TerminalRefusal,
    array_descriptor,
    canonical_identity_binding,
    identity_binding_digest,
    identity_binding_issues,
    manifest_payload,
    payload_digest,
)
from .organ import (
    ActiveOrganCertificate,
    active_organ_certificate,
    validate_active_organ_certificate,
)
from .assembly import (
    HiddenAssemblyCertificate,
    hidden_assembly_certificate,
    validate_hidden_assembly_certificate,
)
from .resultant import (
    HiddenResultantCertificate,
    hidden_resultant_certificate,
    validate_hidden_resultant_certificate,
)
from .delivery import (
    HiddenDeliveryCertificate,
    hidden_delivery_certificate,
    validate_hidden_delivery_certificate,
)
from .factorization import (
    ResultantFiberQuotient,
    ResultantScoreFiberCertificate,
    exact_resultant_quotient,
    resultant_score_fiber_residual,
    resultant_score_fiber_certificate,
    validate_resultant_fiber_quotient,
    validate_resultant_score_fiber_certificate,
)
from .structural_factorization import (
    STRUCTURAL_FACTORIZATION_SCHEMA_VERSION,
    StructuralResultantQuotient,
    StructuralResultantFiberCertificate,
    exact_structural_resultant_quotient,
    structural_resultant_fiber_certificate,
    validate_structural_resultant_quotient,
    validate_structural_resultant_fiber_certificate,
)
from .structural import (
    STRUCTURAL_TERMINAL_SCHEMA_VERSION,
    FiniteTerminalProgram,
    TerminalOrganRecord,
    TerminalAssemblyRecord,
    TerminalResultantRecord,
    TerminalDeliveryRecord,
    FiniteTerminalCertificate,
    finite_terminal_identity_payloads,
    finite_terminal_certificate,
    validate_finite_terminal_certificate,
)

__all__ = [
    "TERMINAL_SCHEMA_VERSION",
    "TerminalRefusal",
    "array_descriptor",
    "canonical_identity_binding",
    "identity_binding_digest",
    "identity_binding_issues",
    "manifest_payload",
    "payload_digest",
    "ActiveOrganCertificate",
    "active_organ_certificate",
    "validate_active_organ_certificate",
    "HiddenAssemblyCertificate",
    "hidden_assembly_certificate",
    "validate_hidden_assembly_certificate",
    "HiddenResultantCertificate",
    "hidden_resultant_certificate",
    "validate_hidden_resultant_certificate",
    "HiddenDeliveryCertificate",
    "hidden_delivery_certificate",
    "validate_hidden_delivery_certificate",
    "ResultantFiberQuotient",
    "ResultantScoreFiberCertificate",
    "exact_resultant_quotient",
    "resultant_score_fiber_residual",
    "resultant_score_fiber_certificate",
    "validate_resultant_fiber_quotient",
    "validate_resultant_score_fiber_certificate",
    "STRUCTURAL_FACTORIZATION_SCHEMA_VERSION",
    "StructuralResultantQuotient",
    "StructuralResultantFiberCertificate",
    "exact_structural_resultant_quotient",
    "structural_resultant_fiber_certificate",
    "validate_structural_resultant_quotient",
    "validate_structural_resultant_fiber_certificate",
    "STRUCTURAL_TERMINAL_SCHEMA_VERSION",
    "FiniteTerminalProgram",
    "TerminalOrganRecord",
    "TerminalAssemblyRecord",
    "TerminalResultantRecord",
    "TerminalDeliveryRecord",
    "FiniteTerminalCertificate",
    "finite_terminal_identity_payloads",
    "finite_terminal_certificate",
    "validate_finite_terminal_certificate",
]
