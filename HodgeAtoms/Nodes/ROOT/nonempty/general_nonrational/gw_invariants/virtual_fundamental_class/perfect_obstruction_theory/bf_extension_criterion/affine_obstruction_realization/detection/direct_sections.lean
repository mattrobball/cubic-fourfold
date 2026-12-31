module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.direct_image_eval
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.section_pair_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.structure_agree

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X)))
local notation "D(" X ")" => schemeStack_isDeligneMumford X
local notation "I(" X ")" => schemeEtaleObj X (𝟙 X)

/-- On the identity charts, direct image evaluates by restriction of scalars. -/
theorem schemeDirectImage_terminal_sections {T U : Scheme.{u}} (f : T ⟶ U)
    (N : SheafOfModules.{u + 1} (O(T))) :
    ∃ z : ((moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap f)
        (D(U)) (D(T)))).obj N).val.obj (op (I(U))) ≃+ N.val.obj (op (I(T))),
      ∀ (r : Γ(U, ⊤)) x, z ((show (O(U)).obj.obj (op (I(U))) from
        schemeEtaleRingEquiv U (𝟙 U) r) • x) =
          (show (O(T)).obj.obj (op (I(T))) from
            schemeEtaleRingEquiv T (𝟙 T) (f.appTop r)) • z x := by
  have h : IsPullback f (𝟙 T) (𝟙 U) f :=
    IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, Category.id_comp]⟩
  obtain ⟨⟨s, hs⟩, hu⟩ := schemeChart_sectionPair_universal f
    (Scheme.Etale.mk (𝟙 U)) (Scheme.Etale.mk (𝟙 T)) f h
  let ev := directImageEval (schemeStackMap f) (D(U)) (D(T)) (I(U)) (I(T)) s N
  have hadd := directImageEval_add (schemeStackMap f) (D(U)) (D(T)) (I(U)) (I(T)) s N
  have hb := directImageEval_bijective (schemeStackMap f) (D(U)) (D(T))
    (I(U)) (I(T)) s (hu s hs) N
  exact ⟨AddEquiv.ofBijective (AddMonoidHom.mk' ev hadd) hb,
    directImageEval_smul_scheme f (𝟙 T) (𝟙 U) f s hs N⟩

end HodgeAtoms.Stack
