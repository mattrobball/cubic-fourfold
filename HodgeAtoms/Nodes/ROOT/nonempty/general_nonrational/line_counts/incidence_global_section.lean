module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.bidegree_koszul_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.bin_coeff_expansion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.tensor_pow_tuple
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.universal_incidence_family.defs
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The product `P^a × P^b` is a scheme over `Spec ℂ`. -/
noncomputable instance incidenceProjPairOver (a b : ℕ) : (projPair a b).Over (Spec (.of ℂ)) :=
  ⟨projPairToBase a b⟩

/-- The pullback to `P^a × P^b` of `O(1)` from the first factor. -/
noncomputable abbrev incidenceL1 (a b : ℕ) : (projPair a b).Modules :=
  (Scheme.Modules.pullback
    (pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom)).obj
    (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) ℂ) ((1 : ℕ) : ℤ))

/-- The pullback to `P^a × P^b` of `O(1)` from the second factor. -/
noncomputable abbrev incidenceL2 (a b : ℕ) : (projPair a b).Modules :=
  (Scheme.Modules.pullback
    (pullback.snd (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom)).obj
    (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (b + 1)) ℂ) ((1 : ℕ) : ℤ))

theorem incidenceL1_def (a b : ℕ) :
    incidenceL1 a b =
      (Scheme.Modules.pullback
        (pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom)).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) ℂ) ((1 : ℕ) : ℤ)) := rfl

theorem incidenceL2_def (a b : ℕ) :
    incidenceL2 a b =
      (Scheme.Modules.pullback
        (pullback.snd (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom)).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (b + 1)) ℂ) ((1 : ℕ) : ℤ)) := rfl

/-- The bidegree line bundle `O(i,j)` on `P^a × P^b`. -/
noncomputable abbrev incidenceBundle (a b : ℕ) (i j : ℕ) : InvertibleSheaf (projPair a b) :=
  bidegreeLineBundle (Spec (.of ℂ)) (standardProjectiveO1 a).1 (standardProjectiveO1 b).1
    (standardProjectiveO1 a).2 (standardProjectiveO1 b).2 i j

/-- The degree-one coordinate section `X_i / 1` of `O(1)` on `P^a`. -/
noncomputable def incidenceTwistSection (a : ℕ) (i : Fin (a + 1)) :
    Γ(Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) ℂ) ((1 : ℕ) : ℤ), ⊤) :=
  Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) ℂ)
    (rfl : ((1 : ℕ) : ℤ) = 1) ⊤
    ⟨MvPolynomial.X i, Proj.X_mem_one ℂ i⟩

theorem incidenceTwistSection_def (a : ℕ) (i : Fin (a + 1)) :
    incidenceTwistSection a i =
      Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) ℂ)
        (rfl : ((1 : ℕ) : ℤ) = 1) ⊤
        ⟨MvPolynomial.X i, Proj.X_mem_one ℂ i⟩ := by unfold incidenceTwistSection; rfl

/-- The pullback of the coordinate section `X_i / 1` to `P^a × P^b` from the first factor. -/
noncomputable def incidenceXi (a b : ℕ) (i : Fin (a + 1)) :
    Γ(incidenceL1 a b, ⊤) :=
  (pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom).pullbackSections
    (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) ℂ) ((1 : ℕ) : ℤ)) ⊤
    (incidenceTwistSection a i)

theorem incidenceXi_def (a b : ℕ) (i : Fin (a + 1)) :
    incidenceXi a b i =
      (pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom).pullbackSections
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) ℂ) ((1 : ℕ) : ℤ)) ⊤
        (incidenceTwistSection a i) := by unfold incidenceXi; rfl

/-- The pullback of the coordinate section `X_j / 1` to `P^a × P^b` from the second factor. -/
noncomputable def incidenceEta (a b : ℕ) (j : Fin (b + 1)) :
    Γ(incidenceL2 a b, ⊤) :=
  (pullback.snd (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom).pullbackSections
    (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (b + 1)) ℂ) ((1 : ℕ) : ℤ)) ⊤
    (incidenceTwistSection b j)

theorem incidenceEta_def (a b : ℕ) (j : Fin (b + 1)) :
    incidenceEta a b j =
      (pullback.snd (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom).pullbackSections
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (b + 1)) ℂ) ((1 : ℕ) : ℤ)) ⊤
        (incidenceTwistSection b j) := by unfold incidenceEta; rfl

/-- The matrix-entry coordinates `(M, N)` as a function on the parameter index set. -/
noncomputable def incidenceX0 (a b : ℕ)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ) :
    ParamIdx a b → ℂ :=
  Sum.elim (fun q : Fin (a + 1) × Fin 6 => M q.1 q.2)
    (fun q : Fin (b + 1) × Fin 6 => N q.1 q.2)

/-- A choice of coefficients for the expansion of the `t^j` binary-form coefficient of `F` in
the coordinates `u`, `v`, independent of the coefficient ring. -/
noncomputable def incidenceCoeff (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ)
    (i j : ℕ) (hij : i + j = 3) :
    (Fin i → Fin (a + 1)) → (Fin j → Fin (b + 1)) → ℂ :=
  Classical.choose (binCoeff_expansion a b F hhom (incidenceX0 a b M N) i j hij)

theorem incidenceCoeff_spec (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ)
    (i j : ℕ) (hij : i + j = 3) (B : Type) [CommRing B] [Algebra ℂ B]
    (u : Fin (a + 1) → B) (v : Fin (b + 1) → B) :
    binCoeff a b F B (fun ι => algebraMap ℂ B (incidenceX0 a b M N ι)) u v j =
      ∑ α : Fin i → Fin (a + 1), ∑ β : Fin j → Fin (b + 1),
        algebraMap ℂ B (incidenceCoeff a b F hhom M N i j hij α β) *
          ((∏ r : Fin i, u (α r)) * ∏ r : Fin j, v (β r)) :=
  Classical.choose_spec (binCoeff_expansion a b F hhom (incidenceX0 a b M N) i j hij) B u v

/-- The base ring map `ℂ → Γ(W, U)` on the product `W = P^a × P^b`. -/
noncomputable def incidenceBaseFun (a b : ℕ) (U : (projPair a b).Opens) :
    ℂ →+* Γ(projPair a b, U) :=
  (((projPair a b).baseRingToStructurePresheaf ℂ).app (op U)).hom

theorem incidenceBaseFun_def (a b : ℕ) (U : (projPair a b).Opens) :
    incidenceBaseFun a b U =
      (((projPair a b).baseRingToStructurePresheaf ℂ).app (op U)).hom := by
  unfold incidenceBaseFun
  rfl

theorem incidence_baseRingToStructurePresheaf_res_gen {R : Type} [CommRing R]
    {X : Scheme.{0}} [X.Over (Spec (.of R))] {U V : X.Opens} (h : V ≤ U) (c : R) :
    X.presheaf.map (homOfLE h).op ((X.baseRingToStructurePresheaf R).app (op U) c) =
      (X.baseRingToStructurePresheaf R).app (op V) c := by
  have h := congrArg (fun f ↦ f.hom c) ((X.baseRingToStructurePresheaf R).naturality (homOfLE h).op)
  simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
    CommRingCat.hom_comp, RingHom.comp_apply] at h
  exact h.symm

theorem incidenceBaseFun_res (a b : ℕ) {U V : (projPair a b).Opens} (h : V ≤ U) (c : ℂ) :
    (projPair a b).presheaf.map (homOfLE h).op (incidenceBaseFun a b U c) =
      incidenceBaseFun a b V c := by
  rw [incidenceBaseFun_def, incidenceBaseFun_def]
  exact incidence_baseRingToStructurePresheaf_res_gen h c

theorem incidenceBaseFun_smul_res (a b : ℕ) (M : (projPair a b).Modules)
    {U V : (projPair a b).Opens} (h : V ≤ U) (c : ℂ) (x : Γ(M, U)) :
    M.presheaf.map (homOfLE h).op (incidenceBaseFun a b U c • x) =
      incidenceBaseFun a b V c • M.presheaf.map (homOfLE h).op x := by
  rw [incidenceBaseFun_def, incidenceBaseFun_def]
  exact Scheme.Modules.presheaf_map_baseRingToStructurePresheaf_smul (R := ℂ) M (homOfLE h) c x

/-- An identification of `O(i,j)` with the monoidal tensor product of the pullbacks of the two
tensor powers of `O(1)`. -/
noncomputable def incidenceBidegreeIso (a b : ℕ) (i j : ℕ) :
    (incidenceBundle a b i j).obj ≅
      TauCeti.tensorPow (incidenceL1 a b) i ⊗ TauCeti.tensorPow (incidenceL2 a b) j := by
  let LA : InvertibleSheaf (projPair a b) :=
    (InvertibleSheaf.pullback
      (pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom)).obj
      (standardProjectiveO1 a).2
  let LB : InvertibleSheaf (projPair a b) :=
    (InvertibleSheaf.pullback
      (pullback.snd (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom)).obj
      (standardProjectiveO1 b).2
  have hbundle : incidenceBundle a b i j =
      InvertibleSheaf.tensorProduct (TauCeti.tensorPow LA i) (TauCeti.tensorPow LB j) := by
    unfold incidenceBundle
    rw [bidegreeLineBundle_def]
  have hA : (TauCeti.tensorPow LA i).obj = TauCeti.tensorPow (incidenceL1 a b) i := by
    rw [InvertibleSheaf.tensorPow_obj]
    change TauCeti.tensorPow ((Scheme.Modules.pullback
      (pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom)).obj
        (standardProjectiveO1 a).2.obj) i = _
    rw [incidenceL1_def, standardProjectiveO1_snd_obj a]
    congr 1
  have hB : (TauCeti.tensorPow LB j).obj = TauCeti.tensorPow (incidenceL2 a b) j := by
    rw [InvertibleSheaf.tensorPow_obj]
    change TauCeti.tensorPow ((Scheme.Modules.pullback
      (pullback.snd (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom)).obj
        (standardProjectiveO1 b).2.obj) j = _
    rw [incidenceL2_def, standardProjectiveO1_snd_obj b]
    congr 1
  have h : (TauCeti.tensorPow LA i).obj ⊗ (TauCeti.tensorPow LB j).obj =
      TauCeti.tensorPow (incidenceL1 a b) i ⊗ TauCeti.tensorPow (incidenceL2 a b) j := by
    rw [hA, hB]
  rw [hbundle]
  exact InvertibleSheaf.tensorProductObjIso (TauCeti.tensorPow LA i)
    (TauCeti.tensorPow LB j) ≪≫ eqToIso h

/-- The monoidal-tensor section whose components are the four coefficients of the binary
cubic `F(s·Mu + t·Nv)` expanded in the coordinate sections. -/
noncomputable def incidenceBidegreeSectionMono (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ)
    (i j : ℕ) (hij : i + j = 3) :
    Γ(TauCeti.tensorPow (incidenceL1 a b) i ⊗ TauCeti.tensorPow (incidenceL2 a b) j, ⊤) :=
  ∑ α : Fin i → Fin (a + 1), ∑ β : Fin j → Fin (b + 1),
    (incidenceBaseFun a b ⊤ (incidenceCoeff a b F hhom M N i j hij α β)) •
      Scheme.Modules.tmulRight (TauCeti.tensorPow (incidenceL1 a b) i)
        (tensorPowTuple (incidenceL2 a b) j (fun r => incidenceEta a b (β r)))
        (tensorPowTuple (incidenceL1 a b) i (fun r => incidenceXi a b (α r)))

theorem incidenceBidegreeSectionMono_def (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ)
    (i j : ℕ) (hij : i + j = 3) :
    incidenceBidegreeSectionMono a b F hhom M N i j hij =
      ∑ α : Fin i → Fin (a + 1), ∑ β : Fin j → Fin (b + 1),
        (incidenceBaseFun a b ⊤ (incidenceCoeff a b F hhom M N i j hij α β)) •
          Scheme.Modules.tmulRight (TauCeti.tensorPow (incidenceL1 a b) i)
            (tensorPowTuple (incidenceL2 a b) j (fun r => incidenceEta a b (β r)))
            (tensorPowTuple (incidenceL1 a b) i (fun r => incidenceXi a b (α r))) := by
  unfold incidenceBidegreeSectionMono
  rfl

/-- The section of `O(i,j)` corresponding to the `s^{3-j} t^j` coefficient of `F(s·Mu + t·Nv)`. -/
noncomputable def incidenceBidegreeSection (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ)
    (i j : ℕ) (hij : i + j = 3) :
    Γ((incidenceBundle a b i j).obj, ⊤) :=
  (incidenceBidegreeIso a b i j).inv.app ⊤
    (incidenceBidegreeSectionMono a b F hhom M N i j hij)

theorem incidenceBidegreeSection_hom (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ)
    (i j : ℕ) (hij : i + j = 3) :
    (incidenceBidegreeIso a b i j).hom.app ⊤
        (incidenceBidegreeSection a b F hhom M N i j hij) =
      incidenceBidegreeSectionMono a b F hhom M N i j hij := by
  let Y := TauCeti.tensorPow (incidenceL1 a b) i ⊗ TauCeti.tensorPow (incidenceL2 a b) j
  change Scheme.Modules.Hom.app (incidenceBidegreeIso a b i j).hom ⊤
      (Scheme.Modules.Hom.app (incidenceBidegreeIso a b i j).inv ⊤
        (incidenceBidegreeSectionMono a b F hhom M N i j hij)) =
    incidenceBidegreeSectionMono a b F hhom M N i j hij
  have h := congrArg (fun φ : Y ⟶ Y =>
      Scheme.Modules.Hom.app φ ⊤ (incidenceBidegreeSectionMono a b F hhom M N i j hij))
    (Iso.inv_hom_id (incidenceBidegreeIso a b i j))
  simpa only [Y, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
    ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using h

/-- The section of `O(3,0)` (coefficient of `s^3`). -/
noncomputable def incidenceSection30 (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ) :
    Γ((incidenceBundle a b 3 0).obj, ⊤) :=
  incidenceBidegreeSection a b F hhom M N 3 0 (by omega)

theorem incidenceSection30_def (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ) :
    incidenceSection30 a b F hhom M N =
      incidenceBidegreeSection a b F hhom M N 3 0 (by omega) := by
  unfold incidenceSection30
  rfl

/-- The section of `O(2,1)` (coefficient of `s^2 t`). -/
noncomputable def incidenceSection21 (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ) :
    Γ((incidenceBundle a b 2 1).obj, ⊤) :=
  incidenceBidegreeSection a b F hhom M N 2 1 (by omega)

theorem incidenceSection21_def (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ) :
    incidenceSection21 a b F hhom M N =
      incidenceBidegreeSection a b F hhom M N 2 1 (by omega) := by
  unfold incidenceSection21
  rfl

/-- The section of `O(1,2)` (coefficient of `s t^2`). -/
noncomputable def incidenceSection12 (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ) :
    Γ((incidenceBundle a b 1 2).obj, ⊤) :=
  incidenceBidegreeSection a b F hhom M N 1 2 (by omega)

theorem incidenceSection12_def (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ) :
    incidenceSection12 a b F hhom M N =
      incidenceBidegreeSection a b F hhom M N 1 2 (by omega) := by
  unfold incidenceSection12
  rfl

/-- The section of `O(0,3)` (coefficient of `t^3`). -/
noncomputable def incidenceSection03 (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ) :
    Γ((incidenceBundle a b 0 3).obj, ⊤) :=
  incidenceBidegreeSection a b F hhom M N 0 3 (by omega)

theorem incidenceSection03_def (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ) :
    incidenceSection03 a b F hhom M N =
      incidenceBidegreeSection a b F hhom M N 0 3 (by omega) := by
  unfold incidenceSection03
  rfl

universe u

/-- The section of a binary biproduct of modules determined by sections of the two summands. -/
noncomputable def incidenceBiprodSection {X : Scheme.{u}} {M N : X.Modules}
    (sM : Γ(M, ⊤)) (sN : Γ(N, ⊤)) : Γ(M ⊞ N, ⊤) :=
  (biprod.inl : M ⟶ M ⊞ N).app ⊤ sM + (biprod.inr : N ⟶ M ⊞ N).app ⊤ sN

theorem incidenceBiprodSection_def {X : Scheme.{u}} {M N : X.Modules}
    (sM : Γ(M, ⊤)) (sN : Γ(N, ⊤)) :
    incidenceBiprodSection sM sN =
      (biprod.inl : M ⟶ M ⊞ N).app ⊤ sM + (biprod.inr : N ⟶ M ⊞ N).app ⊤ sN := by
  unfold incidenceBiprodSection
  rfl

theorem incidenceBiprodSection_fst {X : Scheme.{u}} {M N : X.Modules}
    (sM : Γ(M, ⊤)) (sN : Γ(N, ⊤)) :
    (biprod.fst : M ⊞ N ⟶ M).app ⊤ (incidenceBiprodSection sM sN) = sM := by
  rw [incidenceBiprodSection_def]
  simp only [map_add, map_zero, Scheme.Modules.Hom.comp_app]
  have h1 : ((biprod.fst : M ⊞ N ⟶ M).app ⊤) ((biprod.inl : M ⟶ M ⊞ N).app ⊤ sM) = sM := by
    have h := congrArg (fun φ => Scheme.Modules.Hom.app φ ⊤ sM)
      (biprod.inl_fst (X := M) (Y := N))
    simpa only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
      ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using h
  have h2 : ((biprod.fst : M ⊞ N ⟶ M).app ⊤) ((biprod.inr : N ⟶ M ⊞ N).app ⊤ sN) = 0 := by
    have h := congrArg (fun φ : N ⟶ M => Scheme.Modules.Hom.app φ ⊤ sN)
      (biprod.inr_fst (X := M) (Y := N))
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.zero_app] at h
    change ((Scheme.Modules.Hom.app (biprod.fst : M ⊞ N ⟶ M) ⊤)
      ((Scheme.Modules.Hom.app (biprod.inr : N ⟶ M ⊞ N) ⊤) sN)) = _ at h
    exact h
  rw [h1, h2, add_zero]

theorem incidenceBiprodSection_snd {X : Scheme.{u}} {M N : X.Modules}
    (sM : Γ(M, ⊤)) (sN : Γ(N, ⊤)) :
    (biprod.snd : M ⊞ N ⟶ N).app ⊤ (incidenceBiprodSection sM sN) = sN := by
  rw [incidenceBiprodSection_def]
  simp only [map_add, map_zero, Scheme.Modules.Hom.comp_app]
  have h1 : ((biprod.snd : M ⊞ N ⟶ N).app ⊤) ((biprod.inl : M ⟶ M ⊞ N).app ⊤ sM) = 0 := by
    have h := congrArg (fun φ : M ⟶ N => Scheme.Modules.Hom.app φ ⊤ sM)
      (biprod.inl_snd (X := M) (Y := N))
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.zero_app] at h
    change ((Scheme.Modules.Hom.app (biprod.snd : M ⊞ N ⟶ N) ⊤)
      ((Scheme.Modules.Hom.app (biprod.inl : M ⟶ M ⊞ N) ⊤) sM)) = _ at h
    exact h
  have h2 : ((biprod.snd : M ⊞ N ⟶ N).app ⊤) ((biprod.inr : N ⟶ M ⊞ N).app ⊤ sN) = sN := by
    have h := congrArg (fun φ => Scheme.Modules.Hom.app φ ⊤ sN)
      (biprod.inr_snd (X := M) (Y := N))
    simpa only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
      ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using h
  rw [h1, h2, zero_add]

/-- The section of the Koszul module written as the nested binary biproduct of the four
bidegree line bundles. -/
noncomputable def incidenceKoszulSectionExpr (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ) :
    Γ((((incidenceBundle a b 3 0).obj ⊞ (incidenceBundle a b 2 1).obj) ⊞
        (incidenceBundle a b 1 2).obj) ⊞ (incidenceBundle a b 0 3).obj, ⊤) :=
  incidenceBiprodSection
    (incidenceBiprodSection
      (incidenceBiprodSection
        (incidenceSection30 a b F hhom M N) (incidenceSection21 a b F hhom M N))
      (incidenceSection12 a b F hhom M N))
    (incidenceSection03 a b F hhom M N)

theorem incidenceKoszulSectionExpr_def (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ) :
    incidenceKoszulSectionExpr a b F hhom M N =
      incidenceBiprodSection
        (incidenceBiprodSection
          (incidenceBiprodSection
            (incidenceSection30 a b F hhom M N) (incidenceSection21 a b F hhom M N))
          (incidenceSection12 a b F hhom M N))
        (incidenceSection03 a b F hhom M N) := by
  unfold incidenceKoszulSectionExpr
  rfl

theorem incidenceKoszulModule_expr_eq (a b : ℕ) :
    bidegreeKoszulModule a b =
      ((((incidenceBundle a b 3 0).obj ⊞ (incidenceBundle a b 2 1).obj) ⊞
        (incidenceBundle a b 1 2).obj) ⊞ (incidenceBundle a b 0 3).obj) := by
  simpa only [incidenceBundle] using bidegreeKoszulModule_def a b

/-- The global section of the Koszul module `O(3,0) ⊞ O(2,1) ⊞ O(1,2) ⊞ O(0,3)` on
`P^a × P^b` given by the four binary coefficients of `F(s·Mu + t·Nv)`. -/
noncomputable def incidenceKoszulSection (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ) :
    Γ(bidegreeKoszulModule a b, ⊤) :=
  (eqToIso (incidenceKoszulModule_expr_eq a b)).inv.app ⊤
    (incidenceKoszulSectionExpr a b F hhom M N)

theorem incidenceKoszulSection_hom (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ) :
    (eqToIso (incidenceKoszulModule_expr_eq a b)).hom.app ⊤
        (incidenceKoszulSection a b F hhom M N) =
      incidenceKoszulSectionExpr a b F hhom M N := by
  let Y := ((((incidenceBundle a b 3 0).obj ⊞ (incidenceBundle a b 2 1).obj) ⊞
        (incidenceBundle a b 1 2).obj) ⊞ (incidenceBundle a b 0 3).obj)
  change Scheme.Modules.Hom.app (eqToIso (incidenceKoszulModule_expr_eq a b)).hom ⊤
      (Scheme.Modules.Hom.app (eqToIso (incidenceKoszulModule_expr_eq a b)).inv ⊤
        (incidenceKoszulSectionExpr a b F hhom M N)) =
    incidenceKoszulSectionExpr a b F hhom M N
  have h := congrArg (fun φ : Y ⟶ Y =>
      Scheme.Modules.Hom.app φ ⊤ (incidenceKoszulSectionExpr a b F hhom M N))
    (Iso.inv_hom_id (eqToIso (incidenceKoszulModule_expr_eq a b)))
  simpa only [Y, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
    ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using h

end HodgeAtoms
