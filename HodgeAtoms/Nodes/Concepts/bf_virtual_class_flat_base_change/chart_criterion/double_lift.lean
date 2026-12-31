module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.boundary_sum

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_section_comparison
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_section_comparison.frame_lift
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_section_comparison.transport.api
public import Mathlib.Algebra.Homology.Double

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

open HomologicalComplex MonoidalClosed MonoidalCategory

set_option backward.isDefEq.respectTransparency false in
/-- The signed frame lifting criterion expressed in the actual degrees of
the double complex, with the correction section transported to degree one
of the dual. -/
theorem flatDualSection_double_frame_local_lift_iff (hX : IsDeligneMumford Xₛ)
    (c : ∀ N : StackFiniteLocallyFreeModule Xₛ,
        N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
          (bC).op ⋙ ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).obj
              ((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).obj et(N))).obj)
    (hc : IsFlatSectionComparison F hF hStk site hX c)
    {N₀ N₁ : StackFiniteLocallyFreeModule Xₛ} (δ : N₀.carrier ⟶ N₁.carrier)
    {Y Z : SheafOfModules.{1} (ringCatSheaf Rₑ)} (d : Y ⟶ Z)
    (b₀ : et(N₀) ≅ Z.dual) (b₁ : et(N₁) ≅ Y.dual)
    (hb : (SheafOfModules.restrictScalars (structureSheafComparison Xₛ).hom).map
      (stackFiniteLocallyFree_toEtaleMap δ) ≫ b₁.hom = b₀.hom ≫ (pre d).app (𝟙_ _))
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
    let P := double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)
    let dualR := MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{1} (ringCatSheaf Rₑ)))
    let e := SheafOfModules.dualIso.{1} (R := Rₑ) (doubleXIso₀ d (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).symm
    localFrameBoundary (ringCatSheaf R𝒻) (L.map ((pre (P.d (-1) 0)).app (𝟙_ _))) W
      (fun i => (ringCatSheaf R𝒻).obj.map κ.hom.op (show (ringCatSheaf R𝒻).obj.obj
        (op ((bC).obj x)) from (eqToHom h.symm : CommRingCat.of (ULift.{1}
          (Scheme.Γ.obj (op x.base))) ⟶ _) (ULift.up (a i))))
      (fun i => flatDualSection F hF hStk site hX c (b₁ ≪≫ e) (s i) (κ.hom ≫ (bC).map ψ))
      ((L.map (dualR.map (doubleXIso₀ d (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom.op)).val.app
        (op W) (flatDualSection F hF hStk site hX c b₁ m κ.hom)) ↔
      ∃ R ∈ Scheme.fppfTopology x.base, ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
        ∃ b : N₀.carrier.val.obj (op (restrictPoint x f)),
          δ.val.app (op (restrictPoint x f)) b = N₁.carrier.val.map (restrictPointMap x f).op v := by
  intro L P dualR e
  let j := doubleXIso₁ d (show (ComplexShape.up ℤ).Rel (-1) 0 by decide) (by decide)
  let i := doubleXIso₀ d (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)
  have hd : P.d (-1) 0 ≫ j.hom = i.hom ≫ d := by
    rw [double_d d (show (ComplexShape.up ℤ).Rel (-1) 0 by decide) (by decide)]
    simp only [i, j, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have he : e.hom = dualR.map i.hom.op :=
    SheafOfModules.dualIso_hom.{1} (R := Rₑ) i.symm
  have hs : dualR.map d.op ≫ e.hom =
      (dualR.mapIso j.op).hom ≫ dualR.map (P.d (-1) 0).op := by
    rw [he]
    exact (dualR.map_comp d.op i.hom.op).symm.trans
      ((congrArg (fun f => dualR.map (Quiver.Hom.op f)) hd.symm).trans
        (dualR.map_comp j.hom.op (P.d (-1) 0).op))
  have hb' : (SheafOfModules.restrictScalars (structureSheafComparison Xₛ).hom).map
      (stackFiniteLocallyFree_toEtaleMap δ) ≫ (b₁ ≪≫ e).hom =
      (b₀ ≪≫ dualR.mapIso j.op).hom ≫ dualR.map (P.d (-1) 0).op := by
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, hb, Category.assoc, Category.assoc]
    exact congrArg (b₀.hom ≫ ·) hs
  have ht := flatDualSection_trans F hF hStk site hX c b₁ e m κ.hom
  have ht' : flatDualSection F hF hStk site hX c (b₁ ≪≫ e) m κ.hom =
      (L.map e.hom).val.app (op W) (flatDualSection F hF hStk site hX c b₁ m κ.hom) := ht
  rw [he] at ht'
  erw [← ht']
  rw [localFrameBoundary_iff]
  exact flatDualSection_frame_local_lift_iff F hF hStk site hX c hc δ
    (dualR.map (P.d (-1) 0).op) (b₀ ≪≫ dualR.mapIso j.op) (b₁ ≪≫ e) hb' κ m h ψ a s v hv

end HodgeAtoms.Stack
