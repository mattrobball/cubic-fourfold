module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.Algebra.Homology.Monoidal.KFlat.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.CategoryTheory.Triangulated.LocalizingSubcategory
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
import TauCeti.Algebra.Homology.Monoidal.KFlat.Tensor
import TauCeti.Algebra.Homology.HomotopyCofiber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.FlatKResolution

/-!
# Flat and K-flat resolutions of unbounded complexes of module sheaves

`Flat` is exactness of left tensor. TauCeti's `CochainComplex.IsKFlat` means that the
direct-sum total tensor with any acyclic complex is acyclic. `FlatKResolution` packages a termwise epimorphic
quasi-isomorphism from a K-flat complex with flat terms. The tensor product is Tau Ceti's
sheafified tensor on `SheafOfModules`, identified with the sectionwise tensor by
`SheafOfModules.tensorUnderlyingIso`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})



/-- Every unbounded complex has a flat K-flat resolution, and if `K` vanishes in degrees
above `n` then some resolution vanishes in degrees above `n`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions.exists"]
theorem FlatKResolution.exists :
    (∀ K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ,
      Nonempty (FlatKResolution R K)) ∧
      ∀ (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) (n : ℤ),
        (∀ i, n < i → IsZero (K.X i)) →
          ∃ S : FlatKResolution R K, ∀ i, n < i → IsZero (S.P.X i) := by
  classical
  open ZeroObject in
  let S := SheafOfModules.{u} (ringCatSheaf R)
  have flat_of_preservesFiniteLimits {M : S}
      [PreservesFiniteLimits (tensorLeft M)] : Flat R M :=
    ⟨inferInstance, inferInstance⟩
  have flat_zero : Flat R (0 : S) := by
    have hF : IsZero (tensorLeft (0 : S)) :=
      Functor.isZero _ fun X => by
        rw [IsZero.iff_id_eq_zero]
        have h0 : (𝟙 (0 : S)) = 0 := (IsZero.iff_id_eq_zero (0 : S)).1 (isZero_zero _)
        dsimp [tensorLeft]
        rw [← MonoidalCategory.id_tensorHom_id, h0]
        exact MonoidalPreadditive.zero_tensor (𝟙 X)
    refine ⟨⟨fun J _ _ => (tensorLeft (0 : S)).preservesLimitsOfShape_of_isZero hF J⟩, inferInstance⟩
  have flat_of_iso {F G : S} (e : F ≅ G) (hF : Flat R F) : Flat R G :=
    (exactFunctor _ _).prop_of_iso ((tensoringLeft _).mapIso e) hF
  have flat_biprod {F G : S} (hF : Flat R F) (hG : Flat R G) : Flat R (F ⊞ G) := by
    let H₁ : S ⥤ S := tensorLeft F
    let H₂ : S ⥤ S := tensorLeft G
    have : HasBinaryBiproducts (S ⥤ S) := HasBinaryBiproducts.of_hasBinaryProducts
    have : PreservesBinaryBiproducts (curriedTensor S) :=
      preservesBinaryBiproducts_of_preservesBiproducts _
    have e : tensorLeft (F ⊞ G) ≅ H₁ ⊞ H₂ := (curriedTensor S).mapBiprod F G
    have eL : (pair H₁ H₂).flip ⋙ (evaluation _ _).obj ⟨WalkingPair.left⟩ ≅ H₁ :=
      flipCompEvaluation _ _
    have eR : (pair H₁ H₂).flip ⋙ (evaluation _ _).obj ⟨WalkingPair.right⟩ ≅ H₂ :=
      flipCompEvaluation _ _
    have hF₁ : PreservesFiniteLimits H₁ := hF.1
    have hF₂ : PreservesFiniteColimits H₁ := hF.2
    have hG₁ : PreservesFiniteLimits H₂ := hG.1
    have hG₂ : PreservesFiniteColimits H₂ := hG.2
    refine ⟨?_, ?_⟩
    · have : PreservesFiniteLimits (pair H₁ H₂).flip :=
        preservesFiniteLimits_of_evaluation _ (fun k => by
          rcases k with ⟨_ | _⟩
          · exact preservesFiniteLimits_of_natIso eL.symm
          · exact preservesFiniteLimits_of_natIso eR.symm)
      exact preservesFiniteLimits_of_natIso
        (e ≪≫ biprod.isoProd H₁ H₂ ≪≫ limitIsoFlipCompLim (pair H₁ H₂)).symm
    · have : PreservesFiniteColimits (pair H₁ H₂).flip :=
        preservesFiniteColimits_of_evaluation _ (fun k => by
          rcases k with ⟨_ | _⟩
          · exact preservesFiniteColimits_of_natIso eL.symm
          · exact preservesFiniteColimits_of_natIso eR.symm)
      exact preservesFiniteColimits_of_natIso
        (e ≪≫ biprod.isoCoprod H₁ H₂ ≪≫ colimitIsoFlipCompColim (pair H₁ H₂)).symm
  let a := PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)
  let cov (M : S) : Σ F : S, F ⟶ M :=
    if h : IsZero M then ⟨0, (IsZero.isoZero h).inv⟩
    else
      let P₀ := Projective.over ((SheafOfModules.forget (ringCatSheaf R)).obj M)
      ⟨a.obj P₀,
        a.map (Projective.π ((SheafOfModules.forget (ringCatSheaf R)).obj M)) ≫
          (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) M).hom⟩
  have cover_epi (M : S) : Epi (cov M).2 := by
    by_cases h : IsZero M
    · have hc : cov M = ⟨0, (IsZero.isoZero h).inv⟩ := by simp [cov, h]
      rw [hc]
      infer_instance
    · have hc : cov M =
          ⟨a.obj (Projective.over ((SheafOfModules.forget (ringCatSheaf R)).obj M)),
            a.map (Projective.π ((SheafOfModules.forget (ringCatSheaf R)).obj M)) ≫
              (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) M).hom⟩ := by
        simp [cov, h]
      rw [hc]
      exact epi_comp' (a.map_epi _)
        (IsIso.epi_of_iso (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) M).hom)
  have cover_flat (M : S) : Flat R (cov M).1 := by
    by_cases h : IsZero M
    · have hc : (cov M).1 = 0 := by simp [cov, h]
      simpa [hc] using flat_zero
    · have hc : (cov M).1 =
          a.obj (Projective.over ((SheafOfModules.forget (ringCatSheaf R)).obj M)) := by
        simp [cov, h]
      rw [hc]
      have : Projective (Projective.over ((SheafOfModules.forget (ringCatSheaf R)).obj M)) :=
        Projective.projective_over _
      exact flat_of_preservesFiniteLimits
  have isZero_biprod {A B : S} (hA : IsZero A) (hB : IsZero B) : IsZero (A ⊞ B) :=
    (IsZero.iff_id_eq_zero (A ⊞ B)).2 (biprod.hom_ext' _ _ (hA.eq_of_src _ _) (hB.eq_of_src _ _))
  -- Given a K-flat resolution `π : P ⟶ K` with flat terms and a predicate `p : ℤ → Prop`,
  -- adding the contractible mapping cone of the identity on the zero-differential complex of
  -- flat covers supported on `p` produces a homotopy-equivalent complex `Q` mapping onto `K`
  -- which is epi in every degree `j` with `p (j + 1)` and vanishes wherever `P.X j = 0`,
  -- `¬ p j`, and `¬ p (j + 1)`.
  have addCovers (K P : CochainComplex S ℤ) (π : P ⟶ K) (hπ : QuasiIso π)
      (hflat : ∀ i, Flat R (P.X i)) (hK : P.IsKFlat) (p : ℤ → Prop) :
      ∃ (Q : CochainComplex S ℤ) (f : Q ⟶ K),
        QuasiIso f ∧ CochainComplex.IsKFlat Q ∧ (∀ i, Flat R (Q.X i)) ∧
          (∀ j, p (j + 1) → Epi (f.f j)) ∧
          (∀ j, IsZero (P.X j) → ¬ p j → ¬ p (j + 1) → IsZero (Q.X j)) := by
    let covAt (i : ℤ) : Σ F : S, F ⟶ K.X (i - 1) :=
      if p i then cov (K.X (i - 1)) else ⟨0, 0⟩
    have covAt_flat (i : ℤ) : Flat R (covAt i).1 := by
      by_cases hp : p i
      · have hc : covAt i = cov (K.X (i - 1)) := by simp [covAt, hp]
        rw [hc]
        exact cover_flat _
      · have hc : covAt i = ⟨0, 0⟩ := by simp [covAt, hp]
        rw [hc]
        exact flat_zero
    have covAt_epi (i : ℤ) (hp : p i) : Epi (covAt i).2 := by
      have hc : covAt i = cov (K.X (i - 1)) := by simp [covAt, hp]
      rw [hc]
      exact cover_epi _
    have covAt_zero (i : ℤ) (hp : ¬ p i) : IsZero (covAt i).1 := by
      have hc : covAt i = ⟨0, 0⟩ := by simp [covAt, hp]
      rw [hc]
      exact isZero_zero _
    let L : CochainComplex S ℤ :=
      CochainComplex.of (fun i => (covAt i).1) (fun _ => 0) (fun _ => by simp)
    let α : L ⟶ K :=
      CochainComplex.ofHom (fun i => (covAt i).2 ≫ K.d (i - 1) i) (fun i => by
        have hL : L.d i (i + 1) = 0 := by
          dsimp [L]
          rw [CochainComplex.of_d]
        rw [hL, Category.assoc, K.d_comp_d, comp_zero, zero_comp])
    let sComp (i j : ℤ) : L.X i ⟶ K.X j :=
      if h : j = i - 1 then
        (covAt i).2 ≫ eqToHom (congrArg K.X h.symm)
      else 0
    let hα : Homotopy α 0 :=
      { hom := sComp
        zero := fun i j nh => by
          simp only [sComp]
          split_ifs with h
          · exact (nh (by simp only [ComplexShape.up_Rel]; omega)).elim
          · rfl
        comm := fun i => by
          rw [HomologicalComplex.zero_f, add_zero]
          have hprev : (ComplexShape.up ℤ).Rel (i - 1) i := by simp [ComplexShape.up_Rel]
          have hnext : (ComplexShape.up ℤ).Rel i (i + 1) := by simp [ComplexShape.up_Rel]
          rw [prevD_eq _ hprev, dNext_eq _ hnext]
          have hd : L.d i (i + 1) = 0 := by simp [L, CochainComplex.of_d]
          rw [hd, zero_comp, zero_add]
          simp [sComp, α] }
    let D : CochainComplex S ℤ := homotopyCofiber (𝟙 L)
    have hcontr : Homotopy (𝟙 D) 0 :=
      homotopyCofiber.homotopyToZeroOfId L (fun j => ⟨j - 1, by simp [ComplexShape.up_Rel]⟩)
    let ψ : D ⟶ K := homotopyCofiber.desc (𝟙 L) α hα
    have hψepi (j : ℤ) (hp : p (j + 1)) : Epi (ψ.f j) := by
      have hij : (ComplexShape.up ℤ).Rel j (j + 1) := by simp [ComplexShape.up_Rel]
      have hcomp : Epi (homotopyCofiber.inlX (𝟙 L) (j + 1) j hij ≫ ψ.f j) := by
        rw [show homotopyCofiber.inlX (𝟙 L) (j + 1) j hij ≫ ψ.f j = hα.hom (j + 1) j from
          homotopyCofiber.inlX_desc_f (𝟙 L) α hα (j + 1) j hij]
        have hj : j = (j + 1) - 1 := by omega
        dsimp only [hα, sComp]
        split_ifs
        have : Epi ((covAt (j + 1)).2) := covAt_epi (j + 1) hp
        exact epi_comp _ _
      exact epi_of_epi (homotopyCofiber.inlX (𝟙 L) (j + 1) j hij) (ψ.f j)
    have hDflat (i : ℤ) : Flat R (D.X i) := by
      have hij : (ComplexShape.up ℤ).Rel i (i + 1) := by simp [ComplexShape.up_Rel]
      refine flat_of_iso (homotopyCofiber.XIsoBiprod (𝟙 L) i (i + 1) hij).symm ?_
      exact flat_biprod (covAt_flat (i + 1)) (covAt_flat i)
    have hDzero (i : ℤ) (hi : ¬ p i) (hi1 : ¬ p (i + 1)) : IsZero (D.X i) := by
      have hij : (ComplexShape.up ℤ).Rel i (i + 1) := by simp [ComplexShape.up_Rel]
      refine IsZero.of_iso ?_ (homotopyCofiber.XIsoBiprod (𝟙 L) i (i + 1) hij)
      exact isZero_biprod (covAt_zero (i + 1) hi1) (covAt_zero i hi)
    let Q : CochainComplex S ℤ := P ⊞ D
    let f : Q ⟶ K := biprod.desc π ψ
    have hepi (j : ℤ) (hp : p (j + 1)) : Epi (f.f j) := by
      have : Epi ((biprod.inr : D ⟶ Q).f j ≫ f.f j) := by
        simpa [f, comp_f, biprod.inr_desc] using hψepi j hp
      exact epi_of_epi ((biprod.inr : D ⟶ Q).f j) (f.f j)
    have hQflat (j : ℤ) : Flat R (Q.X j) := by
      refine flat_of_iso (HomologicalComplex.biprodXIso P D j).symm ?_
      exact flat_biprod (hflat j) (hDflat j)
    have hQzero (j : ℤ) (hPj : IsZero (P.X j)) (hj : ¬ p j) (hj1 : ¬ p (j + 1)) :
        IsZero (Q.X j) := by
      refine IsZero.of_iso ?_ (HomologicalComplex.biprodXIso P D j)
      exact isZero_biprod hPj (hDzero j hj hj1)
    have hnull : Homotopy ((biprod.snd : Q ⟶ D) ≫ biprod.inr) (0 : Q ⟶ Q) := by
      let s0 := (hcontr.compRight (biprod.inr : D ⟶ Q)).compLeft (biprod.snd : Q ⟶ D)
      exact (Homotopy.ofEq (by simp)).trans (s0.trans (Homotopy.ofEq (by simp)))
    let hEquiv : HomotopyEquiv Q P :=
      { hom := biprod.fst
        inv := biprod.inl
        homotopyInvHomId := Homotopy.ofEq (by simp)
        homotopyHomInvId :=
          ((Homotopy.ofEq (biprod.total.symm)).trans
              (((Homotopy.refl (biprod.fst ≫ biprod.inl)).add hnull).trans
                (Homotopy.ofEq (by simp)))).symm }
    have hQiso : QuasiIso f := by
      have : QuasiIso π := hπ
      have : QuasiIso (biprod.inl : P ⟶ Q) := hEquiv.quasiIso_inv
      have hcomp : QuasiIso ((biprod.inl : P ⟶ Q) ≫ f) := by
        simpa [f, biprod.inl_desc] using hπ
      exact quasiIso_of_comp_left (biprod.inl : P ⟶ Q) f
    have hQk : CochainComplex.IsKFlat Q := by
      have : P.IsKFlat := hK
      exact CochainComplex.isKFlat_of_homotopyEquiv hEquiv.symm
    exact ⟨Q, f, hQiso, hQk, hQflat, hepi, hQzero⟩
  constructor
  · intro K
    obtain ⟨P, π, hπ, hflat, hK⟩ :=
      CochainComplex.exists_quasiIso_isKFlat_sheafOfModules (R := R) K
    have hflat' : ∀ i, Flat R (P.X i) := fun i =>
      haveI := hflat i
      flat_of_preservesFiniteLimits (M := P.X i)
    obtain ⟨Q, f, hQiso, hQk, hQflat, hepi, _⟩ :=
      addCovers K P π hπ hflat' hK (fun _ => True)
    exact ⟨⟨Q, f, fun j => hepi j trivial, hQiso, hQk, hQflat⟩⟩
  · intro K n hn
    have : K.IsStrictlyLE n := (CochainComplex.isStrictlyLE_iff K n).2 hn
    obtain ⟨P, π, hπ, hflat, hK, hPle⟩ :=
      CochainComplex.exists_quasiIso_isKFlat_sheafOfModules_of_isStrictlyLE (R := R) K n
    have hflat' : ∀ i, Flat R (P.X i) := fun i =>
      haveI := hflat i
      flat_of_preservesFiniteLimits (M := P.X i)
    have hPzero : ∀ i, n < i → IsZero (P.X i) :=
      (CochainComplex.isStrictlyLE_iff P n).1 hPle
    obtain ⟨Q, f, hQiso, hQk, hQflat, hepi_lt, hQzero'⟩ :=
      addCovers K P π hπ hflat' hK (fun i => i ≤ n)
    have hQzero : ∀ i, n < i → IsZero (Q.X i) := fun i hi =>
      hQzero' i (hPzero i hi) (by omega) (by omega)
    have hepi : ∀ i, Epi (f.f i) := fun i => by
      by_cases hi : n < i
      · exact (hn i hi).epi (f.f i)
      · by_cases hlt : i < n
        · exact hepi_lt i (by omega)
        · have hiEq : i = n := by omega
          rw [hiEq]
          have hKd : K.d n (n + 1) = 0 := (hn (n + 1) (by omega)).eq_of_tgt _ _
          have hQd : Q.d n (n + 1) = 0 := (hQzero (n + 1) (by omega)).eq_of_tgt _ _
          have hnext : (ComplexShape.up ℤ).next n = n + 1 :=
            (ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk n (n + 1) rfl)
          have hprev : (ComplexShape.up ℤ).prev n = n - 1 :=
            (ComplexShape.up ℤ).prev_eq' (ComplexShape.up_mk (n - 1) n (sub_add_cancel n 1))
          have : IsIso (Q.iCycles n) := Q.isIso_iCycles n (n + 1) hnext hQd
          have : IsIso (K.iCycles n) := K.isIso_iCycles n (n + 1) hnext hKd
          have : IsIso (homologyMap f n) :=
            (quasiIsoAt_iff_isIso_homologyMap f n).mp (hQiso.quasiIsoAt n)
          have hcomm12 : Q.toCycles (n - 1) n ≫ cyclesMap f n =
              f.f (n - 1) ≫ K.toCycles (n - 1) n := by
            rw [← cancel_mono (K.iCycles n)]
            simp only [Category.assoc, cyclesMap_i, toCycles_i_assoc, toCycles_i]
            exact (Hom.comm f (n - 1) n).symm
          let S2 := ShortComplex.mk (K.toCycles (n - 1) n) (K.homologyπ n)
            (K.toCycles_comp_homologyπ (n - 1) n)
          let φ : ShortComplex.mk (Q.toCycles (n - 1) n) (Q.homologyπ n)
              (Q.toCycles_comp_homologyπ (n - 1) n) ⟶ S2 :=
            { τ₁ := f.f (n - 1)
              τ₂ := cyclesMap f n
              τ₃ := homologyMap f n
              comm₁₂ := hcomm12.symm
              comm₂₃ := (homologyπ_naturality f n).symm }
          have hEx : S2.Exact :=
            ShortComplex.exact_of_g_is_cokernel S2
              (K.homologyIsCokernel (n - 1) n hprev)
          have : Epi (f.f (n - 1)) := hepi_lt (n - 1) (by omega)
          have : Epi (cyclesMap f n) := by
            simpa using ShortComplex.epi_τ₂_of_exact_of_epi φ hEx
          have hfac : f.f n = inv (Q.iCycles n) ≫ cyclesMap f n ≫ K.iCycles n := by
            rw [← cancel_epi (Q.iCycles n), IsIso.hom_inv_id_assoc]
            exact (cyclesMap_i f n).symm
          rw [hfac]
          infer_instance
    exact ⟨⟨Q, f, hepi, hQiso, hQk, hQflat⟩, hQzero⟩



