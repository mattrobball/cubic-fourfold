module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.site_explicit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.site_forward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.square_shift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.boundary_adj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.site_data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.site_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uncut_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.boundary_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.site_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.first_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.direct_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api.ringedToposCotangentDescendedMap_apply
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack



attribute [local instance] _root_.Child1
set_option cleanup.letToHave false
open CategoryTheory.Pretriangulated
/-- The explicit mate on a common base chart respects the connecting map
and the absolute cotangent arrow simultaneously. -/
theorem bigJFixed_ringed_pair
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
    {T : Sheaf M CommRingCat.{1}} {C₀ : Type 1} [SmallCategory C₀] {J₀ : GrothendieckTopology C₀}
    {T₀ : Sheaf J₀ CommRingCat.{1}}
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
    (t : RingedToposMorphism T₀ T)
    {L : DerivedCategory (SheafOfModules.{1} (ringCatSheaf T))}
    (c : L ⟶ DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{1} t.structureMap))
    (K₀ : DerivedCategory (SheafOfModules.{1} (ringCatSheaf R)))
    (L₀ : DerivedCategory (SheafOfModules.{1} (ringCatSheaf R')))
    (a : (unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{1} F) ⟶ K₀⟦(1 : ℤ)⟧)
    (b : (unboundedTotalDirectImage ε').obj (ringedToposCotangentComplex.{1} F') ⟶ L₀⟦(1 : ℤ)⟧)
    (ha : BigJFixedSiteBoundary t.structureMap F ε c a) (hb : BigJFixedSiteBoundary t.structureMap F' ε' c b)
    {JX : DerivedCategory (SheafOfModules.{1} (ringCatSheaf R))}
    {JY : DerivedCategory (SheafOfModules.{1} (ringCatSheaf R'))}
    (l : JX ≅ (unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{1} (t.comp F)))
    (l' : JY ≅ (unboundedTotalDirectImage ε').obj (ringedToposCotangentComplex.{1} (t.comp F')))
    (α : K₀ ⟶ JX) (β : L₀ ⟶ JY)
    :
    let A := (derivedPullbackDirectImageAdjunction.{1} R B ε).derivedAdj
    let A' := (derivedPullbackDirectImageAdjunction.{1} R' B' ε').derivedAdj
    let H := ringedToposTotalLeftPullback R R' η
    let D := ringedToposTotalLeftPullback T B F
    let D' := ringedToposTotalLeftPullback T B' F'
    let R₀ := unboundedTotalDirectImage ε
    let R₁ := unboundedTotalDirectImage ε'
    let i := RingedToposMorphism.inverseImageCompositionComparison t.geometric F.geometric
    let i' := RingedToposMorphism.inverseImageCompositionComparison t.geometric F'.geometric
    let κ := ringedToposCotangentMap t.structureMap (t.comp F).structureMap F (i.inv.app T₀)
      (by exact (CategoryTheory.Iso.inv_hom_id_app_assoc i T₀ _).symm)
    let κ' := ringedToposCotangentMap t.structureMap (t.comp F').structureMap F' (i'.inv.app T₀)
      (by exact (CategoryTheory.Iso.inv_hom_id_app_assoc i' T₀ _).symm)
    let σ := ringedToposIsoSymm (d.trans ((ringedToposCompWhiskerFirstIso iq F').trans
      (RingedToposMorphism.leftUnitor F')))
    let δ := (RingedToposMorphism.associator t F p).trans
      (ringedToposIsoSymm ((RingedToposMorphism.leftUnitor (t.comp F')).trans
        (ringedToposCompWhiskerSecondIso t σ)))
    let m := ringedToposCotangentDescendedMap ε ε' η p q F F' e d
    let n := ringedToposCotangentDescendedMap ε ε' η p (RingedToposMorphism.id T₀)
      (t.comp F) (t.comp F') e δ
    let ρ := ringedToposDerivedPullbackSquareIso ε ε' η p e
    let γ := (ringedToposPastedPullbackComp F p F' σ).hom.app L
    let W := ringedToposTotalLeftPullback B B' p
    letI := unboundedTotalDirectImageCommShift η
    letI : H.CommShift ℤ := (derivedPullbackDirectImageAdjunction R R' η).derivedAdj.leftAdjointCommShift ℤ
    ∀ (_ : IsIso (A'.unit.app (H.obj (K₀⟦(1 : ℤ)⟧))))
      (_ : IsIso (A.counit.app ((D.obj L)⟦(1 : ℤ)⟧)))
      (hk : K₀ = R₀.obj (D.obj L)) (hk' : L₀ = R₁.obj (D'.obj L)),
      α ≫ l.hom = eqToHom hk ≫ R₀.map (D.map c ≫ κ) →
      β ≫ l'.hom = eqToHom hk' ≫ R₁.map (D'.map c ≫ κ') →
      let t := H.map (eqToHom hk) ≫ A'.homEquiv _ _
        (ρ.hom.app _ ≫ W.map (A.counit.app (D.obj L)) ≫ γ) ≫ eqToHom hk'.symm
      IsIso t ∧
      H.map a ≫ (H.commShiftIso 1).hom.app K₀ ≫ t⟦(1 : ℤ)⟧' = m ≫ b ∧
      t ≫ β = H.map α ≫ H.map l.hom ≫ n ≫ l'.inv := by
  intro A A' H D D' R₀ R₁ i i' κ κ' σ δ m n ρ γ W hx hm hk hk' hα hβ t₀
  obtain ⟨v,ζ,r₀,hv,hζ,hr,_,_,h₀⟩ := ha
  obtain ⟨v',ζ',r₁,hv',hζ',hr',hs,_,h₁⟩ := hb
  obtain ⟨g,h,hd,hc,hg⟩ :=
    bigJFixed_boundary_adj t.structureMap F p F' q iq d hζ hζ' hv hv' r₀ r₁ hr hr' c
  let U := ringedToposTotalLeftPullback R B ε
  let V := ringedToposTotalLeftPullback R' B' ε'
  let : R₀.CommShift ℤ := unboundedTotalDirectImageCommShift ε
  let : R₁.CommShift ℤ := unboundedTotalDirectImageCommShift ε'
  let := unboundedTotalDirectImageCommShift p
  let := unboundedTotalDirectImageCommShift η
  let : U.CommShift ℤ := A.leftAdjointCommShift ℤ
  let : V.CommShift ℤ := A'.leftAdjointCommShift ℤ
  let : H.CommShift ℤ := (derivedPullbackDirectImageAdjunction R R' η).derivedAdj.leftAdjointCommShift ℤ
  let : W.CommShift ℤ := (derivedPullbackDirectImageAdjunction B B' p).derivedAdj.leftAdjointCommShift ℤ
  have : A.CommShift ℤ := A.commShift_of_rightAdjoint ℤ
  have : A'.CommShift ℤ := A'.commShift_of_rightAdjoint ℤ
  let j := ringedToposPastedPullbackComp F p F' σ
  let f := ringedToposCotangentBaseChange (t.comp F) (t.comp F') (RingedToposMorphism.id T₀) p δ
  have hh : W.map (D.map c ≫ κ) ≫ f = (j.app L).hom ≫ D'.map c ≫ κ' := by
    have ht' : W.map κ ≫ f = j.hom.app (ringedToposCotangentComplex t) ≫ κ' :=
      bigJFixed_first_naturality_explicit t F p F' σ
    erw [W.map_comp, Category.assoc, ht', ← Category.assoc]
    exact (congrArg (fun x => x ≫ κ') (j.hom.naturality c)).trans (Category.assoc _ _ _)
  have : NatTrans.CommShift ρ.hom ℤ := bigJFixed_square_shift ε ε' η p e
  let θ : H ⟶ U ⋙ W ⋙ R₁ := (H.rightUnitor).inv ≫ Functor.whiskerLeft H A'.unit ≫
    (Functor.associator H V R₁).inv ≫ Functor.whiskerRight ρ.hom R₁ ≫
    (Functor.associator U W R₁).hom
  have θapp (Z) : θ.app Z = A'.unit.app (H.obj Z) ≫ R₁.map (ρ.hom.app Z) := by
    simp [θ]
    erw [Category.id_comp, Category.comp_id]
  have ht : NatTrans.CommShift θ ℤ := by unfold θ; infer_instance
  have tx : IsIso (θ.app (K₀⟦(1 : ℤ)⟧)) := by rw [θapp]; infer_instance
  have ty : IsIso (θ.app K₀) := by
    have eq := NatTrans.shift_app_comm θ (1 : ℤ) K₀
    have : IsIso ((H.commShiftIso 1).hom.app K₀ ≫ (θ.app K₀)⟦(1 : ℤ)⟧') := by rw [eq]; infer_instance
    have := IsIso.of_isIso_comp_left ((H.commShiftIso 1).hom.app K₀) ((θ.app K₀)⟦(1 : ℤ)⟧')
    exact isIso_of_reflects_iso _ (shiftFunctor _ (1 : ℤ))
  let u := ringedToposCotangentBaseChange F F' q p d
  rw [hg] at hc
  have hs0 := bigJFixed_site_explicit A W R₁ (eqToIso hk) l (eqToIso hk') l'
    α β _ _ (j.app L) f hα hβ hh a b _ _ _ _ h₀ h₁ u h hd hc
  have aux := bigJFixed_site_forward H (U ⋙ W ⋙ R₁) θ α β a b _ _ _ hs0
  have hl : θ.app JX ≫ R₁.map (W.map (U.map l.hom) ≫
      W.map (A.counit.app (ringedToposCotangentComplex (t.comp F))) ≫ f) ≫ l'.inv =
      H.map l.hom ≫ n ≫ l'.inv := by
    have hn : H.map l.hom ≫ θ.app _ = θ.app JX ≫ R₁.map (W.map (U.map l.hom)) :=
      θ.naturality l.hom
    rw [R₁.map_comp, Category.assoc (R₁.map _), ← reassoc_of% hn, θapp, Category.assoc,
      ← R₁.map_comp_assoc, ← Category.assoc (A'.unit.app _)]
    unfold n
    rw [ringedToposCotangentDescendedMap_apply, Adjunction.homEquiv_unit]
  have hm' : θ.app (R₀.obj (ringedToposCotangentComplex F)) ≫
      R₁.map (W.map (A.counit.app (ringedToposCotangentComplex F)) ≫ u) = m := by
    unfold m
    rw [θapp, Category.assoc, ← R₁.map_comp, ringedToposCotangentDescendedMap_apply,
      Adjunction.homEquiv_unit]
  have ht' : θ.app K₀ ≫ R₁.map (W.map (U.map (eqToHom hk))) ≫
      R₁.map (W.map (A.counit.app (D.obj L)) ≫ γ) ≫ eqToHom hk'.symm = t₀ := by
    have hn : H.map (eqToHom hk) ≫ θ.app _ = θ.app K₀ ≫ R₁.map (W.map (U.map (eqToHom hk))) :=
      θ.naturality _
    rw [← reassoc_of% hn, θapp, Category.assoc, ← R₁.map_comp_assoc, ← Category.assoc (A'.unit.app _)]
    unfold t₀
    rw [Adjunction.homEquiv_unit, Category.assoc]
  erw [hl, hm', ht'] at aux
  exact aux
end HodgeAtoms.Stack
