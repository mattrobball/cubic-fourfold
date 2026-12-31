module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.flat_k_resolution_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- If the degreewise module pullback reflects quasi-isomorphisms between
K-flat complexes with flat terms, then its total left derived functor
reflects isomorphisms. -/
@[blueprint "relative_dm_cotangent_derived_reduction"]
theorem relativeDmCotangent_derived_reduction
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [(Sheaf.modulePullback R S φ).PreservesZeroMorphisms]
    (hRefl : ∀ (P Q : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ),
        (∀ i, Flat R (P.X i)) → (∀ i, Flat R (Q.X i)) →
          CochainComplex.IsKFlat P → CochainComplex.IsKFlat Q →
          ∀ (f : P ⟶ Q),
            QuasiIso ((Sheaf.modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ) |>.map f) →
              QuasiIso f) :
    (Sheaf.ringedToposTotalLeftPullback R S φ).ReflectsIsomorphisms := by
  let ModR := SheafOfModules.{w} (ringCatSheaf R)
  let ModS := SheafOfModules.{w} (ringCatSheaf S)
  let qR := HomotopyCategory.quotient ModR (ComplexShape.up ℤ)
  let qS := HomotopyCategory.quotient ModS (ComplexShape.up ℤ)
  let qDerived := qR ⋙ DerivedCategory.Qh (C := ModR)
  let pullbackComplex := (Sheaf.modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)
  let T := pullbackComplex ⋙ (qS ⋙ DerivedCategory.Qh (C := ModS))
  obtain ⟨hAdd, hDerived, e, hCanonical, hNaturality, hRoofBundle⟩ :=
    CategoryTheory.Sheaf.ringedToposTotalLeftPullback_flatKResolution_comparison R S φ
  letI : (Sheaf.modulePullback R S φ).Additive := hAdd
  let Fder :=
    (@Functor.mapHomotopyCategory _ _ _ _ _ _ _ (Sheaf.modulePullback R S φ) hAdd
      (ComplexShape.up ℤ)) ⋙ DerivedCategory.Qh (C := ModS)
  let W := HomotopyCategory.quasiIso ModR (ComplexShape.up ℤ)
  letI : Fder.HasLeftDerivedFunctor W := hDerived
  let LF := @Functor.totalLeftDerived _ _ _ _ _ _ Fder
    (DerivedCategory.Qh (C := ModR)) W _ hDerived
  refine ⟨?_⟩
  intro X Y f hIso
  letI : IsIso ((Sheaf.ringedToposTotalLeftPullback R S φ).map f) := hIso
  let Xc := qDerived.objPreimage X
  let Yc := qDerived.objPreimage Y
  let eX := qDerived.objObjPreimageIso X
  let eY := qDerived.objObjPreimageIso Y
  let f' : qDerived.obj Xc ⟶ qDerived.obj Yc := eX.hom ≫ f ≫ eY.inv
  have hIso' : IsIso ((Sheaf.ringedToposTotalLeftPullback R S φ).map f') := by
    dsimp only [f']
    simp only [Functor.map_comp]
    infer_instance
  let r : FlatKResolution R Xc := Classical.choice ((FlatKResolution.exists R).1 Xc)
  let s : FlatKResolution R Yc := Classical.choice ((FlatKResolution.exists R).1 Yc)
  obtain ⟨M, a, b, hM, hFlat, ha, hab⟩ := (hRoofBundle Xc Yc f' r s).1
  obtain ⟨hTa, hFormula⟩ := (hRoofBundle Xc Yc f' r s).2 M a b hM hFlat ha hab
  have hTb : IsIso (T.map b) := by
    have hLeft : IsIso (LF.map f' ≫ (e Yc s).hom) := by
      have : IsIso (LF.map f') := hIso'
      infer_instance
    rw [hFormula] at hLeft
    letI : IsIso (T.map a) := hTa
    letI : IsIso ((e Xc r).hom ≫ inv (T.map a) ≫ T.map b) := hLeft
    have hInner : IsIso (inv (T.map a) ≫ T.map b) :=
      IsIso.of_isIso_comp_left (e Xc r).hom (inv (T.map a) ≫ T.map b)
    have hInvA : IsIso (inv (T.map a)) := inferInstance
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ (inv (T.map a)) (T.map b) hInvA hInner
  have hPullHomotopy :
      HomotopyCategory.quasiIso ModS (ComplexShape.up ℤ) (qS.map (pullbackComplex.map b)) := by
    apply (DerivedCategory.isIso_Qh_map_iff (qS.map (pullbackComplex.map b))).1
    exact hTb
  have hPull : QuasiIso (pullbackComplex.map b) :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff (pullbackComplex.map b)).1 hPullHomotopy
  have hb : QuasiIso b :=
    hRefl M s.P hFlat s.flat_terms hM s.kFlat b hPull
  have hAiso : IsIso (qDerived.map a) := by
    change IsIso (DerivedCategory.Qh.map (qR.map a))
    exact (DerivedCategory.isIso_Qh_map_iff (qR.map a)).2
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff a).2 ha)
  have hRiso : IsIso (qDerived.map r.toK) := by
    change IsIso (DerivedCategory.Qh.map (qR.map r.toK))
    exact (DerivedCategory.isIso_Qh_map_iff (qR.map r.toK)).2
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff r.toK).2 r.quasi_iso)
  have hBiso : IsIso (qDerived.map b) := by
    change IsIso (DerivedCategory.Qh.map (qR.map b))
    exact (DerivedCategory.isIso_Qh_map_iff (qR.map b)).2
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff b).2 hb)
  have hSiso : IsIso (qDerived.map s.toK) := by
    change IsIso (DerivedCategory.Qh.map (qR.map s.toK))
    exact (DerivedCategory.isIso_Qh_map_iff (qR.map s.toK)).2
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff s.toK).2 s.quasi_iso)
  letI : IsIso (qDerived.map a) := hAiso
  letI : IsIso (qDerived.map r.toK) := hRiso
  letI : IsIso (qDerived.map b) := hBiso
  letI : IsIso (qDerived.map s.toK) := hSiso
  have hf' : IsIso f' := by
    haveI : IsIso (qDerived.map a ≫ qDerived.map r.toK) := inferInstance
    have hComp : IsIso (qDerived.map a ≫ qDerived.map r.toK ≫ f') := by
      rw [hab]
      infer_instance
    have hComp' : IsIso ((qDerived.map a ≫ qDerived.map r.toK) ≫ f') := by
      simpa only [Category.assoc] using hComp
    exact @IsIso.of_isIso_comp_left _ _ _ _ _
      (qDerived.map a ≫ qDerived.map r.toK) f' (inferInstance) hComp'
  have hf : IsIso f := by
    haveI : IsIso f' := hf'
    have hTransport : IsIso (eX.inv ≫ f' ≫ eY.hom) := inferInstance
    simpa [f', Category.assoc] using hTransport
  exact hf

end HodgeAtoms.Stack
