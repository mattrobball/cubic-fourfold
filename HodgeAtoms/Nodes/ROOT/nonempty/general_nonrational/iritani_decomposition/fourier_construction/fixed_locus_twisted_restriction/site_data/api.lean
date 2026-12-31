module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.site_data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.site_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uncut_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.boundary_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_mate
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack


set_option backward.isDefEq.respectTransparency false
attribute [local instance] _root_.Child1
set_option cleanup.letToHave false
/-- The isomorphism of the corrected shifted terms carries the transitivity
arrows into each other over the cotangent comparison of the two sites. -/
theorem bigJFixed_site_mate
    {C C' D D' E : Type 1}
    [SmallCategory C] [SmallCategory C'] [SmallCategory D] [SmallCategory D']
    [SmallCategory E]
    {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
    {K : GrothendieckTopology D} {K' : GrothendieckTopology D'}
    {M : GrothendieckTopology E}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify J' AddCommGrpCat.{1}] [J'.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify K' AddCommGrpCat.{1}] [K'.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [M.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify M AddCommGrpCat.{1}] [M.WEqualsLocallyBijective AddCommGrpCat.{1}]
    {R : Sheaf J CommRingCat.{1}} {R' : Sheaf J' CommRingCat.{1}}
    {B : Sheaf K CommRingCat.{1}} {B' : Sheaf K' CommRingCat.{1}}
    {T : Sheaf M CommRingCat.{1}} {T₀ : Sheaf M CommRingCat.{1}}
    (ε : RingedToposMorphism R B) (ε' : RingedToposMorphism R' B')
    (η : RingedToposMorphism R R')
    (p : RingedToposMorphism B B') (q : RingedToposMorphism T T)
    (F : RingedToposMorphism T B) (F' : RingedToposMorphism T B')
    (e : RingedToposMorphism.Iso (ε.comp p) (η.comp ε'))
    (d : RingedToposMorphism.Iso (F.comp p) (q.comp F'))
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R'))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf B))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf B'))]


    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf T))]
    (iq : RingedToposMorphism.Iso q (RingedToposMorphism.id _))
    (t : T₀ ⟶ T)
    {L : DerivedCategory (SheafOfModules.{1} (ringCatSheaf T))}
    (c : L ⟶ DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{1} t))
    (K₀ : DerivedCategory (SheafOfModules.{1} (ringCatSheaf R)))
    (L₀ : DerivedCategory (SheafOfModules.{1} (ringCatSheaf R')))
    (a : (unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{1} F) ⟶ K₀⟦(1 : ℤ)⟧)
    (b : (unboundedTotalDirectImage ε').obj (ringedToposCotangentComplex.{1} F') ⟶ L₀⟦(1 : ℤ)⟧)
    (ha : BigJFixedSiteBoundary t F ε c a) (hb : BigJFixedSiteBoundary t F' ε' c b) :
    let A := (derivedPullbackDirectImageAdjunction.{1} R B ε).derivedAdj
    let A' := (derivedPullbackDirectImageAdjunction.{1} R' B' ε').derivedAdj

    let U := ringedToposTotalLeftPullback R B ε
    let V := ringedToposTotalLeftPullback R' B' ε'
    let W := ringedToposTotalLeftPullback B B' p
    let v := A'.counit.app (ringedToposCotangentComplex.{1} F')
    let m := ringedToposCotangentBaseChange.{1} F F' q p d

    let u := A.counit.app (ringedToposCotangentComplex.{1} F)
    ∀ (_ : IsIso u) (_ : IsIso v)
      (_ : IsIso (A.counit.app (((ringedToposTotalLeftPullback T B F).obj L)⟦(1 : ℤ)⟧)))
      (_ : IsIso (A'.counit.app (((ringedToposTotalLeftPullback T B' F').obj L)⟦(1 : ℤ)⟧))),
    ∃ i : W.obj (U.obj (K₀⟦(1 : ℤ)⟧)) ≅ V.obj (L₀⟦(1 : ℤ)⟧),
      W.map (U.map a) ≫ i.hom = W.map u ≫ m ≫ inv v ≫ V.map b := by
  intro A A' U V W v m u hu hv hm hn
  obtain ⟨z,ζ,r,hz,hζ,hr,_,k,hk⟩ := ha
  obtain ⟨z',ζ',s,hz',hζ',hs,hi,l,hl⟩ := hb
  obtain ⟨g,h,hd,hc,_⟩ := bigJFixed_boundary_comparison t F p F' q iq d hζ hζ' hz hz' r s hr hs c
  let X := (unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{1} F)
  let Y := (unboundedTotalDirectImage ε').obj (ringedToposCotangentComplex.{1} F')
  let := unboundedTotalDirectImageCommShift ε
  let := unboundedTotalDirectImageCommShift ε'
  let w := (ringedToposDerivedPullbackSquareIso ε ε' η p e).app X
  refine bigJFixed_tower_mate (G := ringedToposCotangentComplex.{1} F)
    (H := ringedToposCotangentComplex.{1} F') A A' W a b (Iso.refl X) (Iso.refl Y)
    ((shiftFunctor _ (1 : ℤ)).mapIso (eqToIso k) ≪≫
      (((unboundedTotalDirectImage ε).commShiftIso 1).app _).symm)
    ((shiftFunctor _ (1 : ℤ)).mapIso (eqToIso l) ≪≫
      (((unboundedTotalDirectImage ε').commShiftIso 1).app _).symm) _ _ _ _
    ?_ ?_ m g h hd hc (asIso u) (asIso v) ?_ ?_ w
  · rw [Iso.refl_hom, Category.id_comp]
    exact hk
  · rw [Iso.refl_hom, Category.id_comp]
    exact hl
  · rw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  · rw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp]
    rfl

end HodgeAtoms.Stack
