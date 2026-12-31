module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_section_comparison
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_section_comparison.linear_combination
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.local_lift.dual.api

public section

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over S))
  (site : @StackBigFlatSite S F (fun T => hF (op T)))

set_option quotPrecheck false in
local notation "Xₛ" => (StackOver.ofSlice F hF hStk).X
set_option quotPrecheck false in
local notation "Rₑ" => structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
set_option quotPrecheck false in
local notation "R𝒻" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site
set_option quotPrecheck false in
local notation "J𝒻" => (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
  (StackBigFlatSite.siteTopology site)
set_option quotPrecheck false in
local notation "bC" => sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} (Pseudofunctor.CoGrothendieck F))
set_option quotPrecheck false in
local notation "et(" N ")" => (SheafOfModules.restrictScalars (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
  (stackFiniteLocallyFree_toEtale N)

/-- Local lifting of the signed sum of flat frame sections is detected on the
base scheme after restricting the frame along the given map of points. -/
theorem flatDualSection_frame_local_lift_iff (hX : IsDeligneMumford Xₛ)
    (c : ∀ N : StackFiniteLocallyFreeModule Xₛ,
        N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
          (bC).op ⋙ ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).obj
              ((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).obj et(N))).obj)
    (hc : IsFlatSectionComparison F hF hStk site hX c)
    {N₀ N₁ : StackFiniteLocallyFreeModule Xₛ} (δ : N₀.carrier ⟶ N₁.carrier)
    {D₀ D₁ : SheafOfModules.{1} (ringCatSheaf Rₑ)} (d : D₀ ⟶ D₁)
    (b₀ : et(N₀) ≅ D₀) (b₁ : et(N₁) ≅ D₁)
    (hb : (SheafOfModules.restrictScalars (structureSheafComparison Xₛ).hom).map
      (stackFiniteLocallyFree_toEtaleMap δ) ≫ b₁.hom = b₀.hom ≫ d)
    {x : (Xₛ).toSchPseudofunctor.CoGrothendieck} {W : AsSmall.{1} F.CoGrothendieck}
    (κ : W ≅ (bC).obj x) (m : N₁.carrier.val.obj (op x))
    (h : (R𝒻).obj.obj (op ((bC).obj x)) = CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))))
    {y : (Xₛ).toSchPseudofunctor.CoGrothendieck} (ψ : x ⟶ y)
    {n : ℕ} (a : Fin n → Scheme.Γ.obj (op x.base)) (s : Fin n → N₁.carrier.val.obj (op y))
    (v : N₁.carrier.val.obj (op x))
    (hv : v = -(∑ i, (show (ringCatSheaf (StackBigFlatSite.structureSheaf (Xₛ).toSchPseudofunctor
        (Xₛ).isGroupoid)).obj.obj (op x) from a i) •
          (show N₁.carrier.val.obj (op x) from N₁.carrier.val.map ψ.op (s i))) - m) :
    let L := Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
    (∃ R ∈ J𝒻 W, ∀ ⦃Z : AsSmall.{1} F.CoGrothendieck⦄ (r : Z ⟶ W), R r →
      ∃ b : (L.obj D₀).val.obj (op Z), (L.map d).val.app (op Z) b =
        (L.obj D₁).val.map r.op
          ((∑ i, (-(ringCatSheaf R𝒻).obj.map κ.hom.op (show (ringCatSheaf R𝒻).obj.obj
            (op ((bC).obj x)) from (eqToHom h.symm : CommRingCat.of (ULift.{1}
              (Scheme.Γ.obj (op x.base))) ⟶ _) (ULift.up (a i)))) •
                flatDualSection F hF hStk site hX c b₁ (s i) (κ.hom ≫ (bC).map ψ)) -
            flatDualSection F hF hStk site hX c b₁ m κ.hom)) ↔
      ∃ R ∈ Scheme.fppfTopology x.base, ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
        ∃ b : N₀.carrier.val.obj (op (restrictPoint x f)),
          δ.val.app (op (restrictPoint x f)) b = N₁.carrier.val.map (restrictPointMap x f).op v := by
  intro L
  refine Iff.trans ?_ (flatDualSection_local_lift_iff F hF hStk site hX c hc δ d b₀ b₁ hb κ v)
  let t : Fin n → N₁.carrier.val.obj (op x) := fun i => N₁.carrier.val.map ψ.op (s i)
  have he : (fun i => flatDualSection F hF hStk site hX c b₁ (s i) (κ.hom ≫ (bC).map ψ)) =
      (fun i => flatDualSection F hF hStk site hX c b₁ (t i) κ.hom) :=
    funext fun i => flatDualSection_comp_map F hF hStk site hX c b₁ ψ (s i) κ.hom
  have hs := flatDualSection_linear_combination F hF hStk site hX c hc b₁ m κ.hom h a t
  rw [← hv] at hs
  simp only [hs, congrFun he]
  exact Iff.rfl

end HodgeAtoms.Stack
