module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.FiniteFunctionFieldExtensionAlongMorphism
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import Mathlib.FieldTheory.FinTrdeg
import TauCeti.AlgebraicGeometry.Scheme.FunctionField
import TauCeti.LinearAlgebra.Basis.Semilinear

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Function-field degrees of the resolved graph maps: if `p₁ : Ytilde ⟶ Y_V` is birational
and `p₂ ≫ r_W = p₁ ≫ r_V ≫ q` with `r_V`, `r_W` birational, then `p₁` has
function-field degree `1` and `p₂` has function-field degree equal to the residue degree of
`q` at the generic point of `V`. -/
@[blueprint "dominant_graph_resolution.degrees"]
theorem dominantResolutionDegrees
    (k : ℕ) (V W Y_V Y_W Ytilde : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral V.left] [AlgebraicGeometry.IsIntegral W.left] [AlgebraicGeometry.IsIntegral Y_V.left] [AlgebraicGeometry.IsIntegral Y_W.left]
    [AlgebraicGeometry.IsIntegral Ytilde.left]
    [IsProjective V.hom] [IsProjective W.hom]
    (hVDim : topologicalKrullDim V.left = (k : WithBot ℕ∞))
    (hWDim : topologicalKrullDim W.left = (k : WithBot ℕ∞))
    (q : V ⟶ W) [IsDominant q.left]
    (r_V : Y_V ⟶ V) (r_W : Y_W ⟶ W)
    (hr_V : Scheme.BirationalOver r_V.left (𝟙 V.left))
    (hr_W : Scheme.BirationalOver r_W.left (𝟙 W.left))
    (p₁ : Ytilde ⟶ Y_V) (p₂ : Ytilde ⟶ Y_W)
    [IsDominant p₁.left] [IsDominant p₂.left]
    (hp₁ : Scheme.BirationalOver p₁.left (𝟙 Y_V.left))
    (hcomm : p₂ ≫ r_W = p₁ ≫ r_V ≫ q) :
    finiteFunctionFieldExtensionAlongMorphism ℂ p₁.left = some 1 ∧
    finiteFunctionFieldExtensionAlongMorphism ℂ p₂.left =
      some (q.left.residueDegree (genericPoint V.left)) := by
  have hbir : ∀ {A B : Scheme} [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B] (g : A ⟶ B) [IsDominant g]
      (h : Scheme.BirationalOver g (𝟙 B)), IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) := by
    intro A B _ _ g hg h
    obtain ⟨φ, hφ⟩ := h
    have hcomm : φ.iso.hom ≫ φ.target.ι = φ.source.ι ≫ g := by
      have hh : φ.iso.hom ≫ φ.target.ι ≫ (𝟙 B) = φ.source.ι ≫ g := hφ
      rwa [Category.comp_id] at hh
    haveI : Nonempty A := ⟨genericPoint A⟩
    haveI : Nonempty B := ⟨genericPoint B⟩
    haveI : Nonempty φ.source := by
      obtain ⟨x, hx⟩ := φ.dense_source.nonempty
      exact ⟨⟨x, hx⟩⟩
    haveI : Nonempty φ.target := by
      obtain ⟨x, hx⟩ := φ.dense_target.nonempty
      exact ⟨⟨x, hx⟩⟩
    haveI : IsDominant φ.source.ι := inferInstance
    haveI : IsDominant φ.target.ι := inferInstance
    have hφoi := (AlgebraicGeometry.isIso_iff_isOpenImmersion_and_surjective φ.iso.hom).mp
      inferInstance
    haveI : IsOpenImmersion φ.iso.hom := hφoi.1
    haveI : Surjective φ.iso.hom := hφoi.2
    haveI : IsDominant φ.iso.hom := inferInstance
    haveI : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap φ.source.ι) := inferInstance
    haveI : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap φ.target.ι) := inferInstance
    haveI : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap φ.iso.hom) := inferInstance
    have heq : AlgebraicGeometry.Scheme.Hom.functionFieldMap φ.target.ι ≫ (AlgebraicGeometry.Scheme.Hom.functionFieldMap φ.iso.hom) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) ≫ (AlgebraicGeometry.Scheme.Hom.functionFieldMap φ.source.ι) := by
      rw [← Scheme.Hom.functionFieldMap_comp, ← Scheme.Hom.functionFieldMap_comp]
      simp only [hcomm]
    have hab : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap g ≫ (AlgebraicGeometry.Scheme.Hom.functionFieldMap φ.source.ι)) := by
      rw [← heq]
      infer_instance
    exact IsIso.of_isIso_comp_right (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) (AlgebraicGeometry.Scheme.Hom.functionFieldMap φ.source.ι)
  have hdeg1 : ∀ {A B : Scheme} [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B]
      [A.Over (Spec (.of ℂ))] [B.Over (Spec (.of ℂ))] (g : A ⟶ B)
      [g.IsOver (Spec (.of ℂ))] [IsDominant g], IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) →
      finiteFunctionFieldExtensionAlongMorphism ℂ g = some 1 := by
    intro A B _ _ _ _ g _ _ hiso
    classical
    letI : Algebra B.functionField A.functionField := (g.functionFieldAlgHom ℂ).toRingHom.toAlgebra
    obtain ⟨ψ, hfψ, hψf⟩ := hiso.out
    have hfinrank1 : Module.finrank B.functionField A.functionField = 1 := by
      rw [finrank_eq_one_iff']
      refine ⟨1, one_ne_zero, fun w => ⟨ψ.hom w, ?_⟩⟩
      have hh := ConcreteCategory.congr_hom hψf w
      simpa [← Algebra.algebraMap_eq_smul_one, RingHom.algebraMap_toAlgebra,
        Scheme.Hom.functionFieldAlgHom_apply] using hh
    have hfin : Module.Finite B.functionField A.functionField :=
      Module.finite_of_finrank_pos (by rw [hfinrank1]; exact Nat.one_pos)
    unfold finiteFunctionFieldExtensionAlongMorphism
    rw [if_pos hfin, hfinrank1]
  have hfinrank : ∀ {A B : Scheme} [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B]
      [A.Over (Spec (.of ℂ))] [B.Over (Spec (.of ℂ))] (g : A ⟶ B)
      [g.IsOver (Spec (.of ℂ))] [IsDominant g],
      letI : Algebra B.functionField A.functionField := (g.functionFieldAlgHom ℂ).toRingHom.toAlgebra
      Module.finrank B.functionField A.functionField =
        g.residueDegree (genericPoint A) := by
    intro A B _ _ _ _ g _ _
    classical
    letI : Algebra B.functionField A.functionField := (g.functionFieldAlgHom ℂ).toRingHom.toAlgebra
    set x := genericPoint A with hx_def
    have hgen : g x = genericPoint B := Scheme.Hom.genericPoint_eq_of_isDominant g
    have hbij : ∀ (X : Scheme) [AlgebraicGeometry.IsIntegral X] (c : X), c = genericPoint X →
        Function.Bijective (X.residue c) := by
      rintro X _ c rfl
      exact ⟨(show X.functionField →+* _ from (X.residue (genericPoint X)).hom).injective,
        X.residue_surjective _⟩
    have hss : ∀ (d : B) (h : d = genericPoint B), Function.Bijective
        (B.presheaf.stalkSpecializes (specializes_of_eq h)) := by
      rintro _ rfl
      rw [TopCat.Presheaf.stalkSpecializes_refl]
      exact Function.bijective_id
    set eB : B.functionField ≃+* B.residueField (g x) :=
      RingEquiv.ofBijective
        ((B.presheaf.stalkSpecializes (specializes_of_eq hgen)) ≫ B.residue (g x)).hom
        ((hbij B _ hgen).comp (hss _ hgen)) with heB
    set eA : A.functionField ≃+* A.residueField x :=
      RingEquiv.ofBijective (A.residue x).hom (hbij A x rfl) with heA
    letI : Algebra (B.residueField (g x)) (A.residueField x) :=
      (g.residueFieldMap x).hom.toAlgebra
    have hcompat : (algebraMap (B.residueField (g x)) (A.residueField x)).comp eB.toRingHom =
        eA.toRingHom.comp (algebraMap B.functionField A.functionField) := by
      have hφ : B.presheaf.stalkSpecializes (specializes_of_eq hgen) ≫ g.stalkMap x =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) := by
        rw [Scheme.Hom.eq_functionFieldMap_iff, Spec.map_comp_assoc,
          Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
          Scheme.SpecMap_stalkMap_fromSpecStalk]
      ext a
      have h := ConcreteCategory.congr_hom (Scheme.residue_residueFieldMap g x)
        (B.presheaf.stalkSpecializes (specializes_of_eq hgen) a)
      have h3 : AlgebraicGeometry.Scheme.Hom.functionFieldMap g a =
          g.stalkMap x (B.presheaf.stalkSpecializes (specializes_of_eq hgen) a) :=
        (ConcreteCategory.congr_hom hφ a).symm
      simpa [heB, heA, h3, RingHom.algebraMap_toAlgebra, RingEquiv.coe_toRingHom,
        RingEquiv.coe_ofBijective, AlgHom.coe_toRingHom,
        Scheme.Hom.functionFieldAlgHom_apply] using h
    have hf := Algebra.finrank_eq_of_equiv_equiv eB eA hcompat
    exact hf
  have hdom : ∀ {A B : Scheme} [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B] (g : A ⟶ B)
      (h : Scheme.BirationalOver g (𝟙 B)), IsDominant g := by
    intro A B _ _ g h
    obtain ⟨φ, hφ⟩ := h
    have hcomm : φ.iso.hom ≫ φ.target.ι = φ.source.ι ≫ g := by
      have hh : φ.iso.hom ≫ φ.target.ι ≫ (𝟙 B) = φ.source.ι ≫ g := hφ
      rwa [Category.comp_id] at hh
    haveI : Surjective φ.iso.hom :=
      ((AlgebraicGeometry.isIso_iff_isOpenImmersion_and_surjective φ.iso.hom).mp
        inferInstance).2
    have hsurj : Function.Surjective φ.iso.hom := Scheme.Hom.surjective φ.iso.hom
    have hrange : (φ.target : Set B) ⊆ Set.range g := by
      intro y hy
      obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
      refine ⟨φ.source.ι x, ?_⟩
      have hh : φ.target.ι (φ.iso.hom x) = g (φ.source.ι x) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hcomm]
      rw [hx] at hh
      have h3 : φ.target.ι ⟨y, hy⟩ = y := rfl
      rw [h3] at hh
      exact hh.symm
    exact ⟨fun b => closure_mono hrange (φ.dense_target b)⟩
  have hfin : letI : Algebra W.left.functionField V.left.functionField :=
      (q.left.functionFieldAlgHom ℂ).toRingHom.toAlgebra
      FiniteDimensional W.left.functionField V.left.functionField := by
    classical
    letI : Algebra W.left.functionField V.left.functionField :=
      (q.left.functionFieldAlgHom ℂ).toRingHom.toAlgebra
    letI : V.left.Over (Spec (.of ℂ)) := ⟨V.hom⟩
    letI : W.left.Over (Spec (.of ℂ)) := ⟨W.hom⟩
    haveI : LocallyOfFiniteType V.hom := inferInstance
    haveI : LocallyOfFiniteType W.hom := inferInstance
    haveI : LocallyOfFiniteType (V.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType V.hom)
    haveI : LocallyOfFiniteType (W.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType W.hom)
    haveI hTower : IsScalarTower ℂ W.left.functionField V.left.functionField :=
      IsScalarTower.of_algebraMap_eq fun c => ((q.left.functionFieldAlgHom ℂ).commutes c).symm
    have htrV : topologicalKrullDim V.left = (Algebra.trdeg ℂ V.left.functionField).toNat :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_toNat_trdeg_functionField ℂ
    have htrW : topologicalKrullDim W.left = (Algebra.trdeg ℂ W.left.functionField).toNat :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_toNat_trdeg_functionField ℂ
    have hfinV : Algebra.trdeg ℂ V.left.functionField < Cardinal.aleph0 :=
      trdeg_lt_aleph0 ℂ V.left.functionField
    have hfinW : Algebra.trdeg ℂ W.left.functionField < Cardinal.aleph0 :=
      trdeg_lt_aleph0 ℂ W.left.functionField
    have htrdeg_eq : Algebra.trdeg ℂ V.left.functionField = Algebra.trdeg ℂ W.left.functionField := by
      have hnat : (Algebra.trdeg ℂ V.left.functionField).toNat =
          (Algebra.trdeg ℂ W.left.functionField).toNat := by
        have h3 : (((Algebra.trdeg ℂ V.left.functionField).toNat : ℕ) : WithBot ℕ∞) =
            (((Algebra.trdeg ℂ W.left.functionField).toNat : ℕ) : WithBot ℕ∞) := by
          rw [← htrV, ← htrW, hVDim, hWDim]
        exact_mod_cast h3
      rw [← Cardinal.cast_toNat_of_lt_aleph0 hfinV, ← Cardinal.cast_toNat_of_lt_aleph0 hfinW, hnat]
    have halg : Algebra.IsAlgebraic W.left.functionField V.left.functionField := by
      have hadd : Algebra.trdeg ℂ W.left.functionField +
          Algebra.trdeg W.left.functionField V.left.functionField =
          Algebra.trdeg ℂ V.left.functionField := trdeg_add_eq ℂ W.left.functionField
      rw [htrdeg_eq] at hadd
      have hzero : Algebra.trdeg W.left.functionField V.left.functionField = 0 := by
        have hadd' : Algebra.trdeg W.left.functionField V.left.functionField +
            Algebra.trdeg ℂ W.left.functionField = 0 + Algebra.trdeg ℂ W.left.functionField := by
          rw [add_comm, hadd, zero_add]
        exact (Cardinal.add_right_inj_of_lt_aleph0 hfinW).mp hadd'
      exact trdeg_eq_zero_iff.mp hzero
    have hfin : Module.Finite W.left.functionField V.left.functionField := by
      obtain ⟨U, hU, hUne, hAlgS, htowerS, hfracS, heq⟩ :=
        TauCeti.AlgebraicGeometry.exists_affineOpen_isFractionRing (k := ℂ) (X := V.left)
      letI : Algebra ℂ Γ(V.left, U) := hAlgS
      haveI : IsScalarTower ℂ Γ(V.left, U) V.left.functionField := htowerS
      haveI : IsFractionRing Γ(V.left, U) V.left.functionField := hfracS
      have hFT : Algebra.FiniteType ℂ Γ(V.left, U) := by
        have hImm : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
        have hc : LocallyOfFiniteType (hU.fromSpec ≫ (V.left ↘ Spec (.of ℂ))) := inferInstance
        rw [heq] at hc
        exact RingHom.finiteType_algebraMap.mp (HasRingHomProperty.Spec_iff.mp hc)
      obtain ⟨T₀, hT₀⟩ := hFT.out
      obtain ⟨T, hT⟩ : ∃ T : Finset V.left.functionField,
          IntermediateField.adjoin W.left.functionField (T : Set V.left.functionField) = ⊤ := by
        refine ⟨T₀.image (algebraMap Γ(V.left, U) V.left.functionField), ?_⟩
        rw [eq_top_iff]
        intro x _
        obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Γ(V.left, U)) x
        have hmem : ∀ s : Γ(V.left, U), algebraMap Γ(V.left, U) V.left.functionField s ∈
            IntermediateField.adjoin W.left.functionField
              ((T₀.image (algebraMap Γ(V.left, U) V.left.functionField) : Finset V.left.functionField) :
                Set V.left.functionField) := by
          intro s
          have hs : s ∈ Algebra.adjoin ℂ (T₀ : Set Γ(V.left, U)) := by rw [hT₀]; trivial
          refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hs
          · intro y hy
            exact IntermediateField.subset_adjoin W.left.functionField _
              (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
          · intro c
            rw [← IsScalarTower.algebraMap_apply ℂ Γ(V.left, U) V.left.functionField,
              IsScalarTower.algebraMap_apply ℂ W.left.functionField V.left.functionField]
            exact IntermediateField.algebraMap_mem _ _
          · intro y z _ _ hy hz
            rw [map_add]
            exact add_mem hy hz
          · intro y z _ _ hy hz
            rw [map_mul]
            exact mul_mem hy hz
        exact div_mem (hmem a) (hmem b)
      haveI : Algebra.IsIntegral W.left.functionField V.left.functionField := halg.isIntegral
      have hfdim : FiniteDimensional W.left.functionField
          (IntermediateField.adjoin W.left.functionField (T : Set V.left.functionField)) :=
        IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
      exact Module.Finite.equiv
        ((IntermediateField.equivOfEq hT).trans IntermediateField.topEquiv).toLinearEquiv
    exact hfin
  haveI : IsDominant r_V.left := hdom _ hr_V
  haveI : IsDominant r_W.left := hdom _ hr_W
  haveI : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap r_V.left) := hbir _ hr_V
  haveI : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap r_W.left) := hbir _ hr_W
  haveI : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₁.left) := hbir _ hp₁
  haveI : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap (p₁.left ≫ r_V.left)) := by
    rw [Scheme.Hom.functionFieldMap_comp]
    infer_instance
  have hcommL : p₂.left ≫ r_W.left = (p₁.left ≫ r_V.left) ≫ q.left := by
    have h := congrArg (fun m : Ytilde ⟶ W => m.left) hcomm
    simpa using h
  refine ⟨hdeg1 p₁.left (hbir _ hp₁), ?_⟩
  classical
  have hbridge : ∀ {A B : Scheme} [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B]
      [A.Over (Spec (.of ℂ))] [B.Over (Spec (.of ℂ))] (g : A ⟶ B)
      [g.IsOver (Spec (.of ℂ))] [IsDominant g],
      (letI : Algebra B.functionField A.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra;
        Module.finrank B.functionField A.functionField)
      = (letI : Algebra B.functionField A.functionField := (g.functionFieldAlgHom ℂ).toRingHom.toAlgebra;
        Module.finrank B.functionField A.functionField) := by
    intro A B _ _ _ _ g _ _
    have hEq : (g.functionFieldAlgHom ℂ).toRingHom = (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom := by
      ext a
      simp
    have hAlg : (g.functionFieldAlgHom ℂ).toRingHom.toAlgebra =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra := congrArg RingHom.toAlgebra hEq
    rw [hAlg]
  have hsqr : (letI : Algebra W.left.functionField V.left.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap q.left).hom.toAlgebra;
      Module.finrank W.left.functionField V.left.functionField)
    = (letI : Algebra Y_W.left.functionField Ytilde.left.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₂.left).hom.toAlgebra;
      Module.finrank Y_W.left.functionField Ytilde.left.functionField) := by
    let : Algebra W.left.functionField V.left.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap q.left).hom.toAlgebra
    let : Algebra Y_W.left.functionField Ytilde.left.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₂.left).hom.toAlgebra
    let σQ : W.left.functionField ≃+* Y_W.left.functionField :=
      (asIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap r_W.left)).commRingCatIsoToRingEquiv
    let σP : V.left.functionField ≃+* Ytilde.left.functionField :=
      (asIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap (p₁.left ≫ r_V.left))).commRingCatIsoToRingEquiv
    have hcomm_ff : ∀ x : W.left.functionField,
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₂.left) (σQ x) = σP (AlgebraicGeometry.Scheme.Hom.functionFieldMap q.left x) := by
      intro x
      have hff : AlgebraicGeometry.Scheme.Hom.functionFieldMap (p₂.left ≫ r_W.left) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap ((p₁.left ≫ r_V.left) ≫ q.left)) := by
        congr 1
      rw [Scheme.Hom.functionFieldMap_comp, Scheme.Hom.functionFieldMap_comp] at hff
      exact congrArg (fun φ : W.left.functionField ⟶ Ytilde.left.functionField => φ x) hff
    have : RingHomInvPair σQ.toRingHom σQ.symm.toRingHom :=
      ⟨RingHom.ext fun x => σQ.symm_apply_apply x, RingHom.ext fun x => σQ.apply_symm_apply x⟩
    have : RingHomInvPair σQ.symm.toRingHom σQ.toRingHom :=
      ⟨RingHom.ext fun x => σQ.apply_symm_apply x, RingHom.ext fun x => σQ.symm_apply_apply x⟩
    let eLin : V.left.functionField ≃ₛₗ[σQ.toRingHom] Ytilde.left.functionField :=
      { toFun := σP
        invFun := σP.symm
        left_inv := σP.left_inv
        right_inv := σP.right_inv
        map_add' := σP.map_add
        map_smul' := fun r x => by
          change σP (AlgebraicGeometry.Scheme.Hom.functionFieldMap q.left r * x) = (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₂.left) (σQ r) * σP x
          rw [map_mul, hcomm_ff] }
    exact eLin.finrank_eqₛₗ
  letI : Algebra W.left.functionField V.left.functionField :=
    (q.left.functionFieldAlgHom ℂ).toRingHom.toAlgebra
  letI : Algebra Y_W.left.functionField Ytilde.left.functionField :=
    (p₂.left.functionFieldAlgHom ℂ).toRingHom.toAlgebra
  have hfinrank_q : Module.finrank W.left.functionField V.left.functionField =
      q.left.residueDegree (genericPoint V.left) := hfinrank q.left
  have hfinrank_p2 : Module.finrank Y_W.left.functionField Ytilde.left.functionField =
      q.left.residueDegree (genericPoint V.left) :=
    (hbridge p₂.left).symm.trans (hsqr.symm.trans ((hbridge q.left).trans (hfinrank q.left)))
  have hfin_p2 : Module.Finite Y_W.left.functionField Ytilde.left.functionField := by
    have hposq : 0 < Module.finrank W.left.functionField V.left.functionField := by
      haveI : Module.Finite W.left.functionField V.left.functionField := hfin
      exact Module.finrank_pos_iff.mpr inferInstance
    have hposp : 0 < Module.finrank Y_W.left.functionField Ytilde.left.functionField := by
      rwa [hfinrank_p2, ← hfinrank_q]
    exact Module.finite_of_finrank_pos hposp
  unfold finiteFunctionFieldExtensionAlongMorphism
  rw [if_pos hfin_p2, hfinrank_p2]

end HodgeAtoms
