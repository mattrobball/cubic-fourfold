module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentFromCoherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.affine_etale_presentation_homotopy_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.affine_etale_presentation_homotopy_hom_unique
import StacksFrontier.CategoryTheory.Sites.Cohomology.ObjectSections.DerivedSectionsVanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.affine_etale_gamma_bijective

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

set_option quotPrecheck false in
local notation "EtaleRing(" W ")" => ringCatSheaf
  (structureSheafCommRing (schemeStack W).toSchPseudofunctor)

/-- The forward map on morphisms for the affine étale presentation: every derived morphism
between the two-term finite locally free complexes is the image of a cochain map, two such
cochain maps are homotopic, and applying global sections and passing to homotopy classes
therefore descends to a well-defined additive homomorphism from derived morphisms to
homotopy classes of maps of global sections. -/
private theorem forward_add_hom_exists
    (W : Scheme.{u}) [IsAffine W] [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing(W)))]
    (P P' : CochainComplex (SheafOfModules.{u + 1} (EtaleRing(W))) ℤ)
    (hP : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (P.X i))
    (hP' : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (P'.X i))
    (hFreeP : ∀ i : ℤ, i = -1 ∨ i = 0 → SheafOfModules.isFiniteLocallyFree (EtaleRing(W)) (P.X i))
    (hFreeP' : ∀ i : ℤ, i = -1 ∨ i = 0 → SheafOfModules.isFiniteLocallyFree (EtaleRing(W)) (P'.X i)) :
    let U := ((schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk (𝟙 W))).object
    let Γ := SheafOfModules.evaluation (EtaleRing(W)) (op U)
    let Γc := Γ.mapHomologicalComplex (ComplexShape.up ℤ)
    let Q := DerivedCategory.Q (C := (SheafOfModules.{u + 1} (EtaleRing(W))))
    let q := HomotopyCategory.quotient _ (ComplexShape.up ℤ)
    ∃ e : (Q.obj P ⟶ Q.obj P') →+ (q.obj (Γc.obj P) ⟶ q.obj (Γc.obj P')),
      ∀ f : P ⟶ P', e (Q.map f) = q.map (Γc.map f) := by
  intro U Γ Γc Q q
  set S : (P ⟶ P') →+ (Q.obj P ⟶ Q.obj P') := Q.mapAddHom with hSdef
  set F : (P ⟶ P') →+ (q.obj (Γc.obj P) ⟶ q.obj (Γc.obj P')) :=
    q.mapAddHom.comp Γc.mapAddHom with hFdef
  have hSapply : ∀ f : P ⟶ P', S f = Q.map f := fun f => by simp [hSdef]
  have hFapply : ∀ f : P ⟶ P', F f = q.map (Γc.map f) := fun f => by simp [hFdef]
  have hsurj : Function.Surjective S := by
    intro a
    obtain ⟨f, hf⟩ := affine_etale_presentation_homotopy_lift W P P' hP hP' hFreeP hFreeP' a
    exact ⟨f, by rw [hSapply]; exact hf⟩
  have hker : S.ker ≤ F.ker := by
    intro x hx
    rw [AddMonoidHom.mem_ker, hSapply] at hx
    rw [AddMonoidHom.mem_ker, hFapply]
    have hQQ : Q.map x = Q.map (0 : P ⟶ P') := by simp [hx]
    obtain ⟨h⟩ := affine_etale_presentation_homotopy_hom_unique W P P' hP hP'
      hFreeP hFreeP' x 0 hQQ
    have hΓ : Homotopy (Γc.map x) 0 := by
      have hh := Γ.mapHomotopy h
      rwa [Functor.map_zero] at hh
    exact (HomotopyCategory.quotient_map_eq_zero_iff (Γc.map x)).mpr ⟨hΓ⟩
  refine ⟨S.liftOfSurjective hsurj ⟨F, hker⟩, ?_⟩
  intro f
  rw [← hSapply f, ← hFapply f]
  exact AddMonoidHom.liftOfRightInverse_comp_apply S (Function.surjInv hsurj)
    (Function.rightInverse_surjInv hsurj) ⟨F, hker⟩ f

/-- On an affine chart, evaluating the two-term finite locally free small étale complexes at the
identity étale object identifies derived morphisms with homotopy classes of maps between the
complexes of global sections, additively. -/
@[blueprint "affine_etale_presentation_homotopy_additive_equiv"]
theorem affine_etale_presentation_homotopy_additive_equiv
    (W : Scheme.{u}) [IsAffine W] [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing(W)))]
    (P P' : CochainComplex (SheafOfModules.{u + 1} (EtaleRing(W))) ℤ)
    (hP : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (P.X i))
    (hP' : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (P'.X i))
    (hFreeP : ∀ i : ℤ, i = -1 ∨ i = 0 → SheafOfModules.isFiniteLocallyFree (EtaleRing(W)) (P.X i))
    (hFreeP' : ∀ i : ℤ, i = -1 ∨ i = 0 → SheafOfModules.isFiniteLocallyFree (EtaleRing(W)) (P'.X i)) :
    let U := ((schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk (𝟙 W))).object
    let Γ := SheafOfModules.evaluation (EtaleRing(W)) (op U)
    let Γc := Γ.mapHomologicalComplex (ComplexShape.up ℤ)
    let Q := DerivedCategory.Q (C := (SheafOfModules.{u + 1} (EtaleRing(W))))
    let q := HomotopyCategory.quotient _ (ComplexShape.up ℤ)
    ∃ e : (Q.obj P ⟶ Q.obj P') ≃+ (q.obj (Γc.obj P) ⟶ q.obj (Γc.obj P')),
      ∀ f : P ⟶ P', e (Q.map f) = q.map (Γc.map f) := by
  intro U Γ Γc Q q
  obtain ⟨e, he⟩ := forward_add_hom_exists W P P' hP hP' hFreeP hFreeP'
  have hA : ∀ {F G : SheafOfModules.{u + 1} (EtaleRing(W))}
      (_hF : SheafOfModules.isFiniteLocallyFree (EtaleRing(W)) F)
      (_hG : SheafOfModules.isFiniteLocallyFree (EtaleRing(W)) G),
      Function.Bijective (fun φ : F ⟶ G => Γ.map φ) := by
    intro F G hF hG
    exact affineEtaleGamma_bijective W hF hG
  have hrel01 : (ComplexShape.up ℤ).Rel (0 : ℤ) 1 := by simp
  have hrelm10 : (ComplexShape.up ℤ).Rel (-1 : ℤ) 0 := by simp
  have hrelm2m1 : (ComplexShape.up ℤ).Rel (-2 : ℤ) (-1) := by simp
  refine ⟨AddEquiv.ofBijective e ⟨?_, ?_⟩, ?_⟩
  · intro x y hxy
    obtain ⟨f, hf⟩ := affine_etale_presentation_homotopy_lift W P P' hP hP' hFreeP hFreeP' x
    obtain ⟨g, hg⟩ := affine_etale_presentation_homotopy_lift W P P' hP hP' hFreeP hFreeP' y
    have hΓfg : q.map (Γc.map f) = q.map (Γc.map g) := by
      have h2 := hxy
      rw [← hf, ← hg, he f, he g] at h2
      exact h2
    have hzero : q.map (Γc.map (f - g)) = 0 := by
      rw [Functor.map_sub, Functor.map_sub, hΓfg, sub_self]
    obtain ⟨hΓ⟩ := (HomotopyCategory.quotient_map_eq_zero_iff (Γc.map (f - g))).mp hzero
    obtain ⟨σ, hσ⟩ := (hA (hFreeP 0 (Or.inr rfl)) (hFreeP' (-1) (Or.inl rfl))).2 (hΓ.hom 0 (-1))
    have hσΓ : Γ.map σ = hΓ.hom 0 (-1) := hσ
    have hzP1 : IsZero ((Γc.obj P).X 1) := Γ.map_isZero (hP 1 (by norm_num) (by norm_num))
    have hzP'm2 : IsZero ((Γc.obj P').X (-2)) :=
      Γ.map_isZero (hP' (-2) (by norm_num) (by norm_num))
    have e0 : Γ.map ((f - g).f 0) = Γ.map (σ ≫ P'.d (-1) 0) := by
      have hc := hΓ.comm 0
      rw [dNext_eq _ hrel01, prevD_eq _ hrelm10] at hc
      have hz1 : hΓ.hom 1 0 = 0 := hzP1.eq_of_src _ _
      have hd01 : (Γc.obj P).d 0 1 = 0 := hzP1.eq_of_tgt _ _
      rw [hz1, hd01] at hc
      simp only [comp_zero, zero_add, add_zero, HomologicalComplex.zero_f_apply] at hc
      calc Γ.map ((f - g).f 0) = (Γc.map (f - g)).f 0 := rfl
        _ = hΓ.hom 0 (-1) ≫ (Γc.obj P').d (-1) 0 := hc
        _ = Γ.map σ ≫ Γ.map (P'.d (-1) 0) := by rw [← hσΓ]; rfl
        _ = Γ.map (σ ≫ P'.d (-1) 0) := (Functor.map_comp Γ σ (P'.d (-1) 0)).symm
    have e0' : (f - g).f 0 = σ ≫ P'.d (-1) 0 :=
      (hA (hFreeP 0 (Or.inr rfl)) (hFreeP' 0 (Or.inr rfl))).1 e0
    have em1 : Γ.map ((f - g).f (-1)) = Γ.map (P.d (-1) 0 ≫ σ) := by
      have hc := hΓ.comm (-1)
      rw [dNext_eq _ hrelm10, prevD_eq _ hrelm2m1] at hc
      have hz2 : hΓ.hom (-1) (-2) = 0 := hzP'm2.eq_of_tgt _ _
      rw [hz2] at hc
      simp only [zero_comp, add_zero, HomologicalComplex.zero_f_apply] at hc
      calc Γ.map ((f - g).f (-1)) = (Γc.map (f - g)).f (-1) := rfl
        _ = (Γc.obj P).d (-1) 0 ≫ hΓ.hom 0 (-1) := hc
        _ = Γ.map (P.d (-1) 0) ≫ Γ.map σ := by rw [← hσΓ]; rfl
        _ = Γ.map (P.d (-1) 0 ≫ σ) := (Functor.map_comp Γ (P.d (-1) 0) σ).symm
    have em1' : (f - g).f (-1) = P.d (-1) 0 ≫ σ :=
      (hA (hFreeP (-1) (Or.inl rfl)) (hFreeP' (-1) (Or.inl rfl))).1 em1
    have hnull : Homotopy (f - g) 0 := by
      let homS : ∀ i j : ℤ, P.X i ⟶ P'.X j := fun i j =>
        if h : i = 0 ∧ j = -1 then
          eqToHom (congrArg P.X h.1) ≫ σ ≫ eqToHom (congrArg P'.X h.2.symm)
        else 0
      have hs0eq : homS 0 (-1) = σ := by simp [homS]
      have hne : ∀ {i j : ℤ}, ¬(i = 0 ∧ j = -1) → homS i j = 0 := by
        intro i j hij
        simp [homS, hij]
      refine ⟨homS, ?_, ?_⟩
      · intro i j hij
        apply hne
        rintro ⟨rfl, rfl⟩
        simp at hij
      · intro i
        by_cases hi0 : i = 0
        · subst hi0
          rw [dNext_eq homS hrel01, prevD_eq homS hrelm10, hs0eq,
            hne (show ¬((1 : ℤ) = 0 ∧ (0 : ℤ) = -1) by simp)]
          simp only [comp_zero, zero_add, add_zero, HomologicalComplex.zero_f_apply]
          exact e0'
        by_cases hi1 : i = -1
        · subst hi1
          rw [dNext_eq homS hrelm10, prevD_eq homS hrelm2m1, hs0eq,
            hne (show ¬((-1 : ℤ) = 0 ∧ (-2 : ℤ) = -1) by simp)]
          simp only [zero_comp, add_zero, HomologicalComplex.zero_f_apply]
          exact em1'
        · have hz : (f - g).f i = 0 := (hP i hi1 hi0).eq_of_src _ _
          have hrel : (ComplexShape.up ℤ).Rel i (i + 1) := by simp
          have hrelp : (ComplexShape.up ℤ).Rel (i - 1) i := by simp
          have e1 : homS (i + 1) i = 0 := hne (by
            rintro ⟨h1, -⟩
            apply hi1
            omega)
          have e2 : homS i (i - 1) = 0 := hne (fun h => hi0 h.1)
          rw [dNext_eq homS hrel, prevD_eq homS hrelp, e1, e2, hz]
          simp
    have hQ0 : DerivedCategory.Q.map (f - g) = 0 := by
      have h2 := DerivedCategory.Q_map_eq_of_homotopy _ hnull
      simpa using h2
    have hfg : DerivedCategory.Q.map f = DerivedCategory.Q.map g := by
      have h3 : DerivedCategory.Q.map f - DerivedCategory.Q.map g = 0 := by
        rw [← Functor.map_sub]
        exact hQ0
      exact sub_eq_zero.mp h3
    rw [← hf, ← hg]
    exact hfg
  · intro b
    obtain ⟨h, hh⟩ : ∃ h : Γc.obj P ⟶ Γc.obj P', q.map h = b :=
      ⟨_, Functor.map_preimage _ b⟩
    obtain ⟨fneg, hfneg⟩ :=
      (hA (hFreeP (-1) (Or.inl rfl)) (hFreeP' (-1) (Or.inl rfl))).2 (h.f (-1))
    obtain ⟨fzero, hfzero⟩ :=
      (hA (hFreeP 0 (Or.inr rfl)) (hFreeP' 0 (Or.inr rfl))).2 (h.f 0)
    have hfnegΓ : Γ.map fneg = h.f (-1) := hfneg
    have hfzeroΓ : Γ.map fzero = h.f 0 := hfzero
    have hcommΓ : Γ.map (fneg ≫ P'.d (-1) 0) = Γ.map (P.d (-1) 0 ≫ fzero) := by
      rw [Functor.map_comp, Functor.map_comp, hfnegΓ, hfzeroΓ]
      exact h.comm (-1) 0
    have hfcomm0 : fneg ≫ P'.d (-1) 0 = P.d (-1) 0 ≫ fzero :=
      (hA (hFreeP (-1) (Or.inl rfl)) (hFreeP' 0 (Or.inr rfl))).1 hcommΓ
    have hdP0 : P.d 0 1 = 0 := (hP 1 (by norm_num) (by norm_num)).eq_of_tgt _ _
    have hdPneg : P.d (-2) (-1) = 0 := (hP (-2) (by norm_num) (by norm_num)).eq_of_src _ _
    have hdP'0 : P'.d 0 1 = 0 := (hP' 1 (by norm_num) (by norm_num)).eq_of_tgt _ _
    let fcomp : ∀ i : ℤ, P.X i ⟶ P'.X i := fun i => by
      by_cases hi : i = -1
      · subst hi
        exact fneg
      · by_cases hi0 : i = 0
        · subst hi0
          exact fzero
        · exact 0
    have hfneg' : fcomp (-1) = fneg := by simp [fcomp]
    have hf0' : fcomp 0 = fzero := by simp [fcomp]
    have hfother : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → fcomp i = 0 :=
      fun i hi hi0 => by simp [fcomp, hi, hi0]
    have hfcomm : ∀ i j : ℤ, (ComplexShape.up ℤ).Rel i j →
        fcomp i ≫ P'.d i j = P.d i j ≫ fcomp j := by
      intro i j hij
      simp only [ComplexShape.up_Rel] at hij
      obtain rfl : j = i + 1 := by omega
      by_cases hi : i = -1
      · subst hi
        change fcomp (-1) ≫ P'.d (-1) 0 = P.d (-1) 0 ≫ fcomp 0
        rw [hfneg', hf0']
        exact hfcomm0
      · by_cases hi0 : i = 0
        · subst hi0
          change fcomp 0 ≫ P'.d 0 1 = P.d 0 1 ≫ fcomp 1
          rw [hf0', hfother 1 (by norm_num) (by norm_num), hdP'0, hdP0]
          simp
        · by_cases him2 : i = -2
          · subst him2
            change fcomp (-2) ≫ P'.d (-2) (-1) = P.d (-2) (-1) ≫ fcomp (-1)
            rw [hfother (-2) (by norm_num) (by norm_num), hfneg', hdPneg]
            simp
          · rw [hfother i hi hi0, hfother (i + 1) (by omega) (by omega)]
            simp
    let fmap : P ⟶ P' := ⟨fcomp, hfcomm⟩
    refine ⟨Q.map fmap, ?_⟩
    rw [he fmap, ← hh]
    congr 1
    ext i x
    show (Γ.map (fcomp i)).hom x = (h.f i).hom x
    by_cases hi : i = -1
    · subst hi
      rw [hfneg']
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hfnegΓ) x
    by_cases hi0 : i = 0
    · subst hi0
      rw [hf0']
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hfzeroΓ) x
    · have hz : IsZero ((Γc.obj P).X i) := Γ.map_isZero (hP i hi hi0)
      rw [hfother i hi hi0, Γ.map_zero]
      rw [hz.eq_of_src (h.f i) 0]
  · intro f
    show e (Q.map f) = q.map (Γc.map f)
    exact he f

end HodgeAtoms
