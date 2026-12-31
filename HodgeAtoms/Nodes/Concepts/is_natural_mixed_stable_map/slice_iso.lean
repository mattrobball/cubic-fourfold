module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_iso_of_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.total_iso

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {S : Scheme.{u}} {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    {P : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u,u+1}} (f g : P ⟶ sliceExtension F)

/-- Isomorphisms of the family functors on the slice recover isomorphisms
of the original stack maps when the base maps are the canonical transports. -/
theorem slice_family_iso_iff :
    let A := map f ⋙ sliceExtensionTotalComparison F
    let B := map g ⋙ sliceExtensionTotalComparison F
    Nonempty (f ≅ g) ↔ ∃ t : A ≅ B, ∀ x, (t.hom.app x).base.left =
      eqToHom (((map f).obj x).fiber.2.trans ((map g).obj x).fiber.2.symm) := by
  intro A B
  let J := sliceExtensionTotalComparison F
  have : J.IsEquivalence := sliceExtensionTotalComparison_isEquivalence F
  have test (x : P.CoGrothendieck) (k : (map f).obj x ⟶ (map g).obj x) :
      (J.map k).base.left = eqToHom (((map f).obj x).fiber.2.trans ((map g).obj x).fiber.2.symm) ↔
        k.base = 𝟙 x.base := by
    have h := sliceExtensionTotalComparison_map_base_left F k
    change eqToHom ((map f).obj x).fiber.2.symm ≫ (J.map k).base.left ≫
      eqToHom ((map g).obj x).fiber.2 = k.base at h
    rw [← h]
    constructor
    · intro hk
      rw [hk, eqToHom_trans, eqToHom_trans, eqToHom_refl]
      rfl
    · intro hk
      apply (cancel_epi (eqToHom ((map f).obj x).fiber.2.symm)).mp
      apply (cancel_mono (eqToHom ((map g).obj x).fiber.2)).mp
      rw [Category.assoc, hk, eqToHom_trans, eqToHom_trans, eqToHom_refl]
      rfl
  constructor
  · rintro ⟨i⟩
    refine ⟨Functor.isoWhiskerRight (coGrothendieckMapIsoOfIso i) J, fun x => ?_⟩
    apply (test x ((coGrothendieckMapIsoOfIso i).hom.app x)).mpr
    rw [coGrothendieckMapIsoOfIso_hom_app]
  · rintro ⟨t, ht⟩
    let i (x : P.CoGrothendieck) : (map f).obj x ≅ (map g).obj x := J.preimageIso (t.app x)
    have hi (x) : J.map (i x).hom = t.hom.app x := J.map_preimage _
    have nat {x y} (m : x ⟶ y) : (map f).map m ≫ (i y).hom = (i x).hom ≫ (map g).map m := by
      apply J.map_injective
      rw [J.map_comp, J.map_comp, hi, hi]
      exact t.hom.naturality m
    refine strongTransIso_of_mapIso f g (NatIso.ofComponents i nat) (fun x => ?_)
    exact (test x (i x).hom).mp (by rw [hi]; exact ht x)

/-- The pointwise version of the comparison over test schemes. -/
theorem slice_family_iso_at (x : P.CoGrothendieck)
    (i : (map f ⋙ sliceExtensionTotalComparison F).obj x ≅
      (map g ⋙ sliceExtensionTotalComparison F).obj x)
    (hi : i.hom.base.left = eqToHom (((map f).obj x).fiber.2.trans ((map g).obj x).fiber.2.symm)) :
    ∃ l : (map f).obj x ≅ (map g).obj x, l.hom.base = 𝟙 x.base := by
  let J := sliceExtensionTotalComparison F
  have : J.IsEquivalence := sliceExtensionTotalComparison_isEquivalence F
  let l : (map f).obj x ≅ (map g).obj x := J.preimageIso i
  have hl : J.map l.hom = i.hom := J.map_preimage _
  refine ⟨l, ?_⟩
  have h := sliceExtensionTotalComparison_map_base_left F l.hom
  change eqToHom ((map f).obj x).fiber.2.symm ≫ (J.map l.hom).base.left ≫
    eqToHom ((map g).obj x).fiber.2 = l.hom.base at h
  rw [← h, hl, hi, eqToHom_trans, eqToHom_trans, eqToHom_refl]
  rfl

/-- A common map to the base determines the same slice bases, naturally. -/
theorem slice_family_base_eq (e : f ≫ sliceToBase F ≅ g ≫ sliceToBase F) :
    let A := map f ⋙ sliceExtensionTotalComparison F
    let B := map g ⋙ sliceExtensionTotalComparison F
    ∃ h : ∀ x, (A.obj x).base = (B.obj x).base, ∀ {x y} (m : x ⟶ y),
      (A.map m).base ≫ eqToHom (h y) = eqToHom (h x) ≫ (B.map m).base := by
  intro A B
  have aux {V : Scheme.{u}} (a b : (sliceExtension F).obj ⟨op V⟩)
      (k : ((sliceToBase F).app ⟨op V⟩).toFunctor.obj a ⟶
        ((sliceToBase F).app ⟨op V⟩).toFunctor.obj b) : a.1.base = b.1.base := by
    rcases a with ⟨⟨X, a⟩, ha⟩
    rcases b with ⟨⟨Y, b⟩, hb⟩
    change X.left = V at ha
    change Y.left = V at hb
    subst V
    rcases X with ⟨X, rX, u⟩
    rcases Y with ⟨Y, rY, v⟩
    change Y = X at hb
    subst Y
    have h : u = v := k.eq
    cases h
    have hr : rX = rY := Subsingleton.elim rX rY
    subst hr
    rfl
  let h (x : P.CoGrothendieck) : (A.obj x).base = (B.obj x).base :=
    aux ((map f).obj x).fiber ((map g).obj x).fiber ((e.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)
  refine ⟨h, ?_⟩
  intro x y m
  apply Over.OverMorphism.ext
  change (A.map m).base.left ≫ (eqToHom (h y)).left =
    (eqToHom (h x)).left ≫ (B.map m).base.left
  have ha : (A.map m).base.left = eqToHom ((map f).obj x).fiber.2 ≫ m.base ≫
      eqToHom ((map f).obj y).fiber.2.symm := sliceExtensionTotalComparison_map_base_left_map f m
  have hb : (B.map m).base.left = eqToHom ((map g).obj x).fiber.2 ≫ m.base ≫
      eqToHom ((map g).obj y).fiber.2.symm := sliceExtensionTotalComparison_map_base_left_map g m
  rw [ha, hb, Over.eqToHom_left, Over.eqToHom_left, Category.assoc, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc]

end HodgeAtoms.Stack
