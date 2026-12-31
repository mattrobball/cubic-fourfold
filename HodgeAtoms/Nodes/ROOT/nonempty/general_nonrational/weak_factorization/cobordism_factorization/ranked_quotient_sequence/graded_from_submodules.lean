module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.tensor_power_section_algebra
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
public import TauCeti.CategoryTheory.GradedObject.MonObj
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.LinearAlgebra.LinearEquiv.Basic

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open Scheme.Modules
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj TensorProduct

namespace HodgeAtoms

variable {X Y : Scheme.{0}} (π : X ⟶ Y) [QuasiCompact π] [QuasiSeparated π]
  (L : InvertibleSheaf X)
  (N : ∀ d : ℕ, Y.Modules) [∀ d : ℕ, (N d).IsQuasicoherent]
  (incl : ∀ d : ℕ, N d ⟶ (Scheme.Modules.pushforward π).obj (TauCeti.tensorPow L.obj d))
  (hinj : ∀ d : ℕ, Mono (incl d))
  (oneN : 𝟙_ Y.Modules ⟶ N 0)
  (honeN : oneN ≫ incl 0 =
    Functor.LaxMonoidal.ε (Scheme.Modules.pushforward π) ≫
      (Scheme.Modules.pushforward π).map (𝟙 (𝟙_ X.Modules)))
  (mulN : ∀ m n : ℕ, N m ⊗ N n ⟶ N (m + n))
  (hmulN : ∀ m n : ℕ,
    (incl m ⊗ₘ incl n) ≫
          Functor.LaxMonoidal.μ (Scheme.Modules.pushforward π) _ _ ≫
          (Scheme.Modules.pushforward π).map (HilbertGraph.tensorMul L.obj m n) =
        mulN m n ≫ incl (m + n))


omit [QuasiCompact π] [QuasiSeparated π] [∀ d : ℕ, (N d).IsQuasicoherent] in
/-- Reindexing along an equality of degrees commutes with the inclusions. -/
theorem incl_eqToHom {i j : ℕ} (h : i = j) :
    eqToHom (congrArg N h) ≫ incl j =
      incl i ≫ eqToHom (congrArg (HilbertGraph.sectionGraded π L) h) := by
  subst h
  simp

include π L N incl hinj oneN honeN mulN hmulN in
/-- The unit law for a multiplication on quasi-coherent submodules compatible
with the section multiplication. -/
theorem mulN_one_mul (n : ℕ) :
    (oneN ▷ N n) ≫ mulN 0 n =
      (λ_ (N n)).hom ≫ eqToHom (congrArg N (Nat.zero_add n).symm) := by
  have hsec : ∀ m n : ℕ, (incl m ⊗ₘ incl n) ≫ HilbertGraph.sectionMul π L m n =
      mulN m n ≫ incl (m + n) := by
    intro m n
    rw [HilbertGraph.sectionMul_def]
    exact hmulN m n
  have := hinj (0 + n)
  apply (cancel_mono (incl (0 + n))).mp
  calc ((oneN ▷ N n) ≫ mulN 0 n) ≫ incl (0 + n)
      = ((𝟙_ Y.Modules) ◁ incl n) ≫
          ((HilbertGraph.sectionOne π L ▷ HilbertGraph.sectionGraded π L n) ≫
            HilbertGraph.sectionMul π L 0 n) := by
        simp only [Category.assoc]
        rw [← hsec 0 n, HilbertGraph.sectionOne_def, ← honeN]
        simp only [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, ← Category.assoc, Category.comp_id, Category.id_comp]
    _ = (λ_ (N n)).hom ≫ incl n ≫ eqToHom (congrArg (HilbertGraph.sectionGraded π L) (Nat.zero_add n).symm) := by
        rw [HilbertGraph.sectionMul_one_mul π L n]
        simp only [← Category.assoc, MonoidalCategory.leftUnitor_naturality]
    _ = ((λ_ (N n)).hom ≫ eqToHom (congrArg N (Nat.zero_add n).symm)) ≫ incl (0 + n) := by
        simp only [Category.assoc, ← incl_eqToHom π L N incl (Nat.zero_add n).symm]

include π L N incl hinj oneN honeN mulN hmulN in
/-- The right unit law for a multiplication on quasi-coherent submodules
compatible with the section multiplication. -/
theorem mulN_mul_one (n : ℕ) :
    (N n ◁ oneN) ≫ mulN n 0 =
      (ρ_ (N n)).hom ≫ eqToHom (congrArg N (Nat.add_zero n).symm) := by
  have hsec : ∀ m n : ℕ, (incl m ⊗ₘ incl n) ≫ HilbertGraph.sectionMul π L m n =
      mulN m n ≫ incl (m + n) := by
    intro m n
    rw [HilbertGraph.sectionMul_def]
    exact hmulN m n
  have := hinj (n + 0)
  apply (cancel_mono (incl (n + 0))).mp
  calc ((N n ◁ oneN) ≫ mulN n 0) ≫ incl (n + 0)
      = (incl n ▷ (𝟙_ Y.Modules)) ≫
          ((HilbertGraph.sectionGraded π L n ◁ HilbertGraph.sectionOne π L) ≫
            HilbertGraph.sectionMul π L n 0) := by
        simp only [Category.assoc]
        rw [← hsec n 0, HilbertGraph.sectionOne_def, ← honeN]
        simp only [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, ← Category.assoc, Category.comp_id, Category.id_comp]
    _ = (ρ_ (N n)).hom ≫ incl n ≫ eqToHom (congrArg (HilbertGraph.sectionGraded π L) (Nat.add_zero n).symm) := by
        rw [HilbertGraph.sectionMul_mul_one π L n]
        simp only [← Category.assoc, MonoidalCategory.rightUnitor_naturality]
    _ = ((ρ_ (N n)).hom ≫ eqToHom (congrArg N (Nat.add_zero n).symm)) ≫ incl (n + 0) := by
        simp only [Category.assoc, ← incl_eqToHom π L N incl (Nat.add_zero n).symm]

include π L N incl hinj oneN honeN mulN hmulN in
/-- The associativity law for a multiplication on quasi-coherent submodules
compatible with the section multiplication. -/
theorem mulN_assoc (i j k : ℕ) :
    (mulN i j ▷ N k) ≫ mulN (i + j) k =
      (α_ (N i) (N j) (N k)).hom ≫ (N i ◁ mulN j k) ≫ mulN i (j + k) ≫
        eqToHom (congrArg N (Nat.add_assoc i j k).symm) := by
  have hsec : ∀ m n : ℕ, (incl m ⊗ₘ incl n) ≫ HilbertGraph.sectionMul π L m n =
      mulN m n ≫ incl (m + n) := by
    intro m n
    rw [HilbertGraph.sectionMul_def]
    exact hmulN m n
  have := hinj ((i + j) + k)
  apply (cancel_mono (incl ((i + j) + k))).mp
  calc ((mulN i j ▷ N k) ≫ mulN (i + j) k) ≫ incl ((i + j) + k)
      = ((mulN i j ≫ incl (i + j)) ⊗ₘ incl k) ≫ HilbertGraph.sectionMul π L (i + j) k := by
        simp only [Category.assoc]
        rw [← hsec (i + j) k]
        simp only [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, ← Category.assoc, Category.comp_id, Category.id_comp]
    _ = ((incl i ⊗ₘ incl j) ⊗ₘ incl k) ≫
          ((HilbertGraph.sectionMul π L i j ▷ HilbertGraph.sectionGraded π L k) ≫
            HilbertGraph.sectionMul π L (i + j) k) := by
        rw [← hsec i j]
        simp only [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, ← Category.assoc, Category.comp_id, Category.id_comp]
    _ = (α_ (N i) (N j) (N k)).hom ≫ (N i ◁ mulN j k) ≫
          (((incl i ⊗ₘ incl (j + k)) ≫ HilbertGraph.sectionMul π L i (j + k)) ≫
            eqToHom (congrArg (HilbertGraph.sectionGraded π L) (Nat.add_assoc i j k).symm)) := by
        rw [HilbertGraph.sectionMul_assoc π L i j k]
        simp only [← Category.assoc,
          MonoidalCategory.associator_naturality (incl i) (incl j) (incl k)]
        rw [Category.assoc ((α_ (N i) (N j) (N k)).hom) (incl i ⊗ₘ incl j ⊗ₘ incl k)
            (HilbertGraph.sectionGraded π L i ◁ HilbertGraph.sectionMul π L j k),
          show (incl i ⊗ₘ (incl j ⊗ₘ incl k)) ≫
              (HilbertGraph.sectionGraded π L i ◁ HilbertGraph.sectionMul π L j k) =
            (N i ◁ mulN j k) ≫ (incl i ⊗ₘ incl (j + k)) from by
          calc (incl i ⊗ₘ (incl j ⊗ₘ incl k)) ≫
                (HilbertGraph.sectionGraded π L i ◁ HilbertGraph.sectionMul π L j k)
              = incl i ⊗ₘ ((incl j ⊗ₘ incl k) ≫ HilbertGraph.sectionMul π L j k) := by
                simp only [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom,
                  tensorHom_comp_tensorHom, ← Category.assoc, Category.comp_id, Category.id_comp]
            _ = incl i ⊗ₘ (mulN j k ≫ incl (j + k)) := by rw [hsec j k]
            _ = (N i ◁ mulN j k) ≫ (incl i ⊗ₘ incl (j + k)) := by
              simp only [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom,
                tensorHom_comp_tensorHom, ← Category.assoc, Category.comp_id, Category.id_comp]]
        simp only [Category.assoc]
    _ = (((α_ (N i) (N j) (N k)).hom ≫ (N i ◁ mulN j k) ≫ mulN i (j + k) ≫
          eqToHom (congrArg N (Nat.add_assoc i j k).symm))) ≫ incl ((i + j) + k) := by
        rw [hsec i (j + k)]
        simp only [Category.assoc, ← incl_eqToHom π L N incl (Nat.add_assoc i j k).symm]

include π L N incl hinj oneN honeN mulN hmulN in
/-- The commutativity law for a multiplication on quasi-coherent submodules
compatible with the section multiplication of an invertible sheaf. -/
theorem mulN_comm (i j : ℕ) :
    (β_ (N i) (N j)).hom ≫ mulN j i =
      mulN i j ≫ eqToHom (congrArg N (Nat.add_comm i j)) := by
  have hsec : ∀ m n : ℕ, (incl m ⊗ₘ incl n) ≫ HilbertGraph.sectionMul π L m n =
      mulN m n ≫ incl (m + n) := by
    intro m n
    rw [HilbertGraph.sectionMul_def]
    exact hmulN m n
  have := hinj (j + i)
  apply (cancel_mono (incl (j + i))).mp
  calc ((β_ (N i) (N j)).hom ≫ mulN j i) ≫ incl (j + i)
      = (incl i ⊗ₘ incl j) ≫
          ((β_ (HilbertGraph.sectionGraded π L i) (HilbertGraph.sectionGraded π L j)).hom ≫
            HilbertGraph.sectionMul π L j i) := by
        simp only [Category.assoc]
        rw [← hsec j i]
        simp only [← Category.assoc, ← BraidedCategory.braiding_naturality (incl i) (incl j)]
    _ = ((mulN i j ≫ eqToHom (congrArg N (Nat.add_comm i j)))) ≫ incl (j + i) := by
        rw [HilbertGraph.sectionMul_comm π L i j]
        simp only [← Category.assoc, hsec i j]
        simp only [Category.assoc, incl_eqToHom π L N incl (Nat.add_comm i j)]

omit [QuasiCompact π] [QuasiSeparated π] in
/-- The tensor map of the pushforward sends the product of two sections over `W` to the product
of the same sections over the preimage of `W`. -/
private theorem pushforward_app_tmulRight (F F' : X.Modules) (W : Y.Opens)
    (e : Γ(F', π ⁻¹ᵁ W)) (t : Γ(F, π ⁻¹ᵁ W)) :
    (Functor.LaxMonoidal.μ (Scheme.Modules.pushforward π) F F').app W
      (tmulRight ((Scheme.Modules.pushforward π).obj F)
        (L := (Scheme.Modules.pushforward π).obj F') (U := W) e t) =
      tmulRight F (L := F') (U := π ⁻¹ᵁ W) e t := by
  refine (congrArg _ (tmulRight_apply ((Scheme.Modules.pushforward π).obj F)
    (L := (Scheme.Modules.pushforward π).obj F') (U := W) e t)).trans
      (Eq.trans ?_ (tmulRight_apply F (L := F') (U := π ⁻¹ᵁ W) e t).symm)
  exact SheafOfModules.pushforward_μ_app_tmul π.toRingCatSheafHom F F' (.op W) t e

/-- The symmetry of the tensor product exchanges the factors of a product of sections. -/
private theorem braiding_app_tmulRight {F F' : X.Modules} {U : X.Opens} (e : Γ(F', U))
    (t : Γ(F, U)) : (β_ F F').hom.app U (tmulRight F e t) = tmulRight F' t e := by
  rw [tmulRight_apply, tmulRight_apply]
  have h := congrArg (fun φ => φ.hom (t ⊗ₜ e))
    (Functor.LaxBraided.braided (F := Scheme.Modules.sectionsFunctor U) F F')
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h

omit [QuasiCompact π] [QuasiSeparated π] in
/-- A multiplication `k` on submodules of the pushforwards of two tensor powers of `L` that is
compatible with the multiplication of tensor powers sends the product of sections `b` and `a` to
the product of `a` and `b` in the tensor power. -/
private theorem inclusion_mul_tmulRight {Fn Fm P : Y.Modules} (m n : ℕ)
    (jn : Fn ⟶ (Scheme.Modules.pushforward π).obj (TauCeti.tensorPow L.obj n))
    (jm : Fm ⟶ (Scheme.Modules.pushforward π).obj (TauCeti.tensorPow L.obj m))
    (jp : P ⟶ (Scheme.Modules.pushforward π).obj (TauCeti.tensorPow L.obj (n + m)))
    (k : Fn ⊗ Fm ⟶ P)
    (hk : (jn ⊗ₘ jm) ≫ Functor.LaxMonoidal.μ (Scheme.Modules.pushforward π) _ _ ≫
        (Scheme.Modules.pushforward π).map (HilbertGraph.tensorMul L.obj n m) = k ≫ jp)
    (W : Y.Opens) (a : Γ(Fm, W)) (b : Γ(Fn, W)) :
    jp.app W (k.app W (tmulRight Fn a b)) =
      (TauCeti.tensorPowAddIso L.obj m n).hom.app (π ⁻¹ᵁ W)
        (tmulRight (TauCeti.tensorPow L.obj m) (L := TauCeti.tensorPow L.obj n)
          (U := π ⁻¹ᵁ W) (jn.app W b) (jm.app W a)) := by
  have h1 : (jn ⊗ₘ jm).app W (tmulRight Fn a b) =
      tmulRight _ (jm.app W a) (jn.app W b) := by
    rw [tmulRight_apply, tmulRight_apply]
    have h := congrArg (fun φ => φ.hom (b ⊗ₜ a))
      (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor W) jn jm)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h.symm
  have h2 : HilbertGraph.tensorMul L.obj n m =
      (β_ (TauCeti.tensorPow L.obj n) (TauCeti.tensorPow L.obj m)).hom ≫
        (TauCeti.tensorPowAddIso L.obj m n).hom :=
    (HilbertGraph.tensorMul_def _ _ _).trans (HilbertGraph.core L n m).symm
  have h3 : ∀ (e : Γ(TauCeti.tensorPow L.obj m, π ⁻¹ᵁ W))
      (t : Γ(TauCeti.tensorPow L.obj n, π ⁻¹ᵁ W)),
      (HilbertGraph.tensorMul L.obj n m).app (π ⁻¹ᵁ W) (tmulRight _ e t) =
        (TauCeti.tensorPowAddIso L.obj m n).hom.app (π ⁻¹ᵁ W) (tmulRight _ t e) := by
    intro e t
    rw [h2, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    exact congrArg _ (braiding_app_tmulRight e t)
  have h4 : jp.app W (k.app W (tmulRight Fn a b)) = (k ≫ jp).app W (tmulRight Fn a b) := by
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  have h5 : ((jn ⊗ₘ jm) ≫ Functor.LaxMonoidal.μ (Scheme.Modules.pushforward π) _ _ ≫
        (Scheme.Modules.pushforward π).map (HilbertGraph.tensorMul L.obj n m)).app W
          (tmulRight Fn a b) =
      ((Scheme.Modules.pushforward π).map (HilbertGraph.tensorMul L.obj n m)).app W
        ((Functor.LaxMonoidal.μ (Scheme.Modules.pushforward π) _ _).app W
          ((jn ⊗ₘ jm).app W (tmulRight Fn a b))) := by
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply]
  rw [h4, ← hk, h5, h1]
  exact (congrArg (((Scheme.Modules.pushforward π).map
    (HilbertGraph.tensorMul L.obj n m)).app W)
      (pushforward_app_tmulRight π _ _ W (jm.app W a) (jn.app W b))).trans (h3 _ _)

include hinj honeN mulN hmulN in
/-- A family of quasi-coherent submodules of the pushforwards of the tensor
powers of an invertible sheaf, closed under the unit and the tensor-power
multiplication, is a quasi-coherent graded algebra, with section maps given
by the inclusions. -/
theorem gradedAlgebraOfSubmodules :
    ∃ (A : QuasiCoherentGradedAlgebra Y)
      (hA : A.obj.X = N)
      (sectionMap : ∀ (W : Y.affineOpens) (d : ℕ),
        letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow L.obj d, π ⁻¹ᵁ W.1) :=
          Module.compHom _ (π.app W.1).hom
        (A.obj.gradedSectionsGrading W.1 d) →ₗ[Γ(Y, W.1)]
          Γ(TauCeti.tensorPow L.obj d, π ⁻¹ᵁ W.1)),
      (∀ (W : Y.affineOpens) (d : ℕ), Function.Injective (sectionMap W d)) ∧
      (∀ (W : Y.affineOpens) (d : ℕ) (s : Γ(N d, W.1)),
        sectionMap W d ⟨DirectSum.of _ d (hA.symm ▸ s),
          A.obj.of_mem_gradedSectionsGrading d _⟩ = (incl d).app W.1 s) ∧
      (∀ {W W' : Y.affineOpens} (h : W ≤ W') (d : ℕ)
        (s : A.obj.gradedSectionsGrading W'.1 d),
        letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow L.obj d, π ⁻¹ᵁ W.1) :=
          Module.compHom _ (π.app W.1).hom
        sectionMap W d
          ⟨A.obj.restrictGradedSectionsGradedHom (homOfLE h) s.1,
            (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).map_mem s.2⟩ =
          (TauCeti.tensorPow L.obj d).presheaf.map
            (homOfLE (Set.preimage_mono h : π ⁻¹ᵁ W.1 ≤ π ⁻¹ᵁ W'.1)).op
            (sectionMap W' d s)) ∧
      (∀ W : Y.affineOpens,
        letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow L.obj 0, π ⁻¹ᵁ W.1) :=
          Module.compHom _ (π.app W.1).hom
        sectionMap W 0 ⟨1, SetLike.one_mem_graded _⟩ = (1 : Γ(X, π ⁻¹ᵁ W.1))) ∧
      (∀ (W : Y.affineOpens) (m n : ℕ)
        (s : A.obj.gradedSectionsGrading W.1 m)
        (t : A.obj.gradedSectionsGrading W.1 n),
        letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow L.obj (n + m), π ⁻¹ᵁ W.1) :=
          Module.compHom _ (π.app W.1).hom
        sectionMap W (n + m) ⟨t.1 * s.1, SetLike.mul_mem_graded t.2 s.2⟩ =
          (TauCeti.tensorPowAddIso L.obj m n).hom.app _
            (tmulRight (TauCeti.tensorPow L.obj m) (sectionMap W n t) (sectionMap W m s))) := by
  classical
  let A : QuasiCoherentGradedAlgebra Y :=
    TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.ofHomogeneous N oneN mulN
      (mulN_one_mul π L N incl hinj oneN honeN mulN hmulN)
      (mulN_mul_one π L N incl hinj oneN honeN mulN hmulN)
      (mulN_assoc π L N incl hinj oneN honeN mulN hmulN)
      (mulN_comm π L N incl hinj oneN honeN mulN hmulN)
  have hA : A.obj.X = N :=
    TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.ofHomogeneous_obj_X _ _ _ _ _ _ _
  let S : ∀ (W : Y.affineOpens) (d : ℕ),
      letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow L.obj d, π ⁻¹ᵁ W.1) :=
        Module.compHom _ (π.app W.1).hom
      (A.obj.gradedSectionsGrading W.1 d) →ₗ[Γ(Y, W.1)]
        Γ(TauCeti.tensorPow L.obj d, π ⁻¹ᵁ W.1) := fun W d =>
    (ModuleCat.Hom.hom ((Scheme.Modules.sectionsFunctor W.1).map (incl d))).comp
      ((LinearEquiv.cast (R := Γ(Y, W.1)) (M := fun M : Y.Modules => Γ(M, W.1))
        (congrFun hA d)).toLinearMap.comp
        ((DirectSum.component Γ(Y, W.1) ℕ (fun n => Γ(A.obj.X n, W.1)) d).comp
          (A.obj.gradedSectionsGrading W.1 d).subtype))
  have hS : ∀ (W : Y.affineOpens) (d : ℕ) (s : A.obj.gradedSectionsGrading W.1 d),
      S W d s = (incl d).app W.1
        ((LinearEquiv.cast (R := Γ(Y, W.1)) (M := fun M : Y.Modules => Γ(M, W.1))
          (congrFun hA d)) (DirectSum.component Γ(Y, W.1) ℕ
            (fun n => Γ(A.obj.X n, W.1)) d s.1)) := fun W d s => rfl
  have hcast_congr : ∀ (A' : QuasiCoherentGradedAlgebra Y) (hA' : A'.obj.X = N)
      (W : Y.Opens) (d : ℕ) (x : Γ(A'.obj.X d, W)),
      (LinearEquiv.cast (R := Γ(Y, W)) (M := fun M : Y.Modules => Γ(M, W))
        (congrFun hA' d)) x =
      ((eqToHom (congrFun hA' d)).app W) x := by
    intro A' hA' W d x
    subst hA'
    rfl
  have hcast_symm_congr : ∀ (A' : QuasiCoherentGradedAlgebra Y) (hA' : A'.obj.X = N)
      (W : Y.Opens) (d : ℕ) (x : Γ(N d, W)),
      ((eqToHom (congrFun hA' d).symm).app W) x =
      (LinearEquiv.cast (R := Γ(Y, W)) (M := fun M : Y.Modules => Γ(M, W))
        (congrFun hA' d)).symm x := by
    intro A' hA' W d x
    subst hA'
    rfl
  have hcast_self : ∀ (A' : QuasiCoherentGradedAlgebra Y) (hA' : A'.obj.X = N)
      (W : Y.Opens) (d : ℕ) (s : Γ(N d, W)),
      (LinearEquiv.cast (R := Γ(Y, W)) (M := fun M : Y.Modules => Γ(M, W))
        (congrFun hA' d)) (hA'.symm ▸ s) = s := by
    intro A' hA' W d s
    subst hA'
    rfl
  refine ⟨A, hA, S, ?_, ?_, ?_, ?_, ?_⟩
  · -- injective
    intro W d s t hst
    rw [hS, hS] at hst
    have := hinj d
    have hmono : Function.Injective ((incl d).app W.1) := by
      have : Mono ((Scheme.Modules.sectionsFunctor W.1).map (incl d)) :=
        Functor.map_mono _ _
      exact (ConcreteCategory.mono_iff_injective_of_preservesPullback
        ((Scheme.Modules.sectionsFunctor W.1).map (incl d))).mp inferInstance
    have hab := hmono hst
    have hcomp : DirectSum.component Γ(Y, W.1) ℕ (fun n => Γ(A.obj.X n, W.1)) d s.1 =
        DirectSum.component Γ(Y, W.1) ℕ (fun n => Γ(A.obj.X n, W.1)) d t.1 :=
      (LinearEquiv.cast (R := Γ(Y, W.1)) (M := fun M : Y.Modules => Γ(M, W.1))
        (congrFun hA d)).injective hab
    have hs : s.1 = DirectSum.of _ d
        (DirectSum.component Γ(Y, W.1) ℕ (fun n => Γ(A.obj.X n, W.1)) d s.1) := by
      obtain ⟨a, ha⟩ := DirectSum.mem_summand.mp s.2
      rw [← ha, ← DirectSum.apply_eq_component, DirectSum.of_eq_same]
    have ht : t.1 = DirectSum.of _ d
        (DirectSum.component Γ(Y, W.1) ℕ (fun n => Γ(A.obj.X n, W.1)) d t.1) := by
      obtain ⟨b, hb⟩ := DirectSum.mem_summand.mp t.2
      rw [← hb, ← DirectSum.apply_eq_component, DirectSum.of_eq_same]
    apply Subtype.ext
    rw [hs, ht, hcomp]
  · -- component clause
    intro W d s
    have hcast : (LinearEquiv.cast (R := Γ(Y, W.1)) (M := fun M : Y.Modules => Γ(M, W.1))
        (congrFun hA d)) (hA.symm ▸ s) = s := hcast_self A hA W.1 d s
    rw [hS, ← DirectSum.apply_eq_component, DirectSum.of_eq_same, hcast]
  · -- restriction
    intro W W' h d ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := DirectSum.mem_summand.mp hx
    have hr : A.obj.restrictGradedSectionsGradedHom (homOfLE h) (DirectSum.of _ d a) =
        DirectSum.of _ d ((A.obj.X d).presheaf.map (homOfLE h).op a) := by
      simp only [← GradedRingHom.coe_toRingHom,
        CategoryTheory.CommMon.restrictGradedSectionsGradedHom_toRingHom]
      exact A.obj.restrictGradedSections_of (homOfLE h) d a
    have hcastmap : (LinearEquiv.cast (R := Γ(Y, W.1)) (M := fun M : Y.Modules => Γ(M, W.1))
        (congrFun hA d)) ((A.obj.X d).presheaf.map (homOfLE h).op a) =
      (N d).presheaf.map (homOfLE h).op
        ((LinearEquiv.cast (R := Γ(Y, W'.1)) (M := fun M : Y.Modules => Γ(M, W'.1))
          (congrFun hA d)) a) := by
      have hn := PresheafOfModules.naturality_apply (eqToHom (congrFun hA d)).val
        (homOfLE (show W.1 ≤ W'.1 from h)).op a
      rw [hcast_congr A hA W.1 d, hcast_congr A hA W'.1 d]
      show (ConcreteCategory.hom ((eqToHom (congrFun hA d)).val.app (Opposite.op W.1)))
          ((ConcreteCategory.hom ((A.obj.X d).val.map (homOfLE (show W.1 ≤ W'.1 from h)).op)) a) =
        (ConcreteCategory.hom ((N d).val.map (homOfLE (show W.1 ≤ W'.1 from h)).op))
          ((ConcreteCategory.hom ((eqToHom (congrFun hA d)).val.app (Opposite.op W'.1))) a)
      exact hn
    rw [hS, hS]
    show (incl d).app W.1
        ((LinearEquiv.cast (R := Γ(Y, W.1)) (M := fun M : Y.Modules => Γ(M, W.1))
          (congrFun hA d)) (DirectSum.component Γ(Y, W.1) ℕ (fun n => Γ(A.obj.X n, W.1)) d
            (A.obj.restrictGradedSectionsGradedHom (homOfLE h) (DirectSum.of _ d a)))) =
      (TauCeti.tensorPow L.obj d).presheaf.map
          (homOfLE (Set.preimage_mono h : π ⁻¹ᵁ W.1 ≤ π ⁻¹ᵁ W'.1)).op
        ((incl d).app W'.1
          ((LinearEquiv.cast (R := Γ(Y, W'.1)) (M := fun M : Y.Modules => Γ(M, W'.1))
            (congrFun hA d)) (DirectSum.component Γ(Y, W'.1) ℕ (fun n => Γ(A.obj.X n, W'.1)) d
              (DirectSum.of _ d a))))
    rw [hr, ← DirectSum.apply_eq_component, DirectSum.of_eq_same,
      ← DirectSum.apply_eq_component, DirectSum.of_eq_same, hcastmap]
    show (ConcreteCategory.hom ((incl d).val.app (Opposite.op W.1)))
        ((ConcreteCategory.hom ((N d).val.map (homOfLE (show W.1 ≤ W'.1 from h)).op))
          ((LinearEquiv.cast (R := Γ(Y, W'.1)) (M := fun M : Y.Modules => Γ(M, W'.1))
            (congrFun hA d)) a)) =
      (ConcreteCategory.hom ((TauCeti.tensorPow L.obj d).val.map
          (homOfLE (Set.preimage_mono h : π ⁻¹ᵁ W.1 ≤ π ⁻¹ᵁ W'.1)).op))
        ((ConcreteCategory.hom ((incl d).val.app (Opposite.op W'.1)))
          ((LinearEquiv.cast (R := Γ(Y, W'.1)) (M := fun M : Y.Modules => Γ(M, W'.1))
            (congrFun hA d)) a))
    exact PresheafOfModules.naturality_apply (incl d).val
      (homOfLE (show W.1 ≤ W'.1 from h)).op _
  · -- unit
    intro W
    have hone : (1 : DirectSum ℕ (fun n => Γ(A.obj.X n, W.1))) =
        DirectSum.of _ 0 ((A.obj.toMon.one).app W.1 (1 : Γ(Y, W.1))) := by
      rw [← DirectSum.of_zero_one (fun n => Γ(A.obj.X n, W.1))]
      congr 1
      show GradedMonoid.GOne.one (A := fun n => Γ(A.obj.X n, W.1)) = _
      simp only [CategoryTheory.CommMon.sections_gOne_def, Scheme.Modules.sectionsFunctor_ε]
      rfl
    have honeA : A.obj.toMon.one = oneN ≫ eqToHom (congrFun hA 0).symm :=
      TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.one_ofHomogeneous _ _ _ _ _ _ _
    have hcast : (LinearEquiv.cast (R := Γ(Y, W.1)) (M := fun M : Y.Modules => Γ(M, W.1))
        (congrFun hA 0))
        ((A.obj.toMon.one).app W.1 (1 : Γ(Y, W.1))) = oneN.app W.1 (1 : Γ(Y, W.1)) := by
      have happ : ((oneN ≫ eqToHom (congrFun hA 0).symm).app W.1) (1 : Γ(Y, W.1)) =
          ((eqToHom (congrFun hA 0).symm).app W.1) (oneN.app W.1 (1 : Γ(Y, W.1))) := by
        simp only [Scheme.Modules.Hom.comp_app, hom_comp]
        rfl
      calc (LinearEquiv.cast (R := Γ(Y, W.1)) (M := fun M : Y.Modules => Γ(M, W.1))
            (congrFun hA 0)) ((A.obj.toMon.one).app W.1 (1 : Γ(Y, W.1)))
          = (LinearEquiv.cast (R := Γ(Y, W.1)) (M := fun M : Y.Modules => Γ(M, W.1))
              (congrFun hA 0))
              (((eqToHom (congrFun hA 0).symm).app W.1) (oneN.app W.1 (1 : Γ(Y, W.1)))) :=
            congrArg _ (by rw [honeA]; exact happ)
        _ = oneN.app W.1 (1 : Γ(Y, W.1)) := by
            rw [hcast_symm_congr A hA W.1 0]
            exact LinearEquiv.apply_symm_apply _ _
    rw [hS]
    show (incl 0).app W.1
        ((LinearEquiv.cast (R := Γ(Y, W.1)) (M := fun M : Y.Modules => Γ(M, W.1))
          (congrFun hA 0)) (DirectSum.component Γ(Y, W.1) ℕ (fun n => Γ(A.obj.X n, W.1)) 0
            (1 : DirectSum ℕ (fun n => Γ(A.obj.X n, W.1))))) = (1 : Γ(X, π ⁻¹ᵁ W.1))
    rw [hone, ← DirectSum.apply_eq_component]
    show (incl 0).app W.1
        ((LinearEquiv.cast (R := Γ(Y, W.1)) (M := fun M : Y.Modules => Γ(M, W.1))
          (congrFun hA 0)) ((A.obj.toMon.one).app W.1 (1 : Γ(Y, W.1)))) =
      (1 : Γ(X, π ⁻¹ᵁ W.1))
    rw [hcast]
    have happ2 : (incl 0).app W.1 (oneN.app W.1 (1 : Γ(Y, W.1))) =
        ((oneN ≫ incl 0).app W.1) (1 : Γ(Y, W.1)) := by
      simp only [Scheme.Modules.Hom.comp_app, hom_comp]
      rfl
    rw [happ2, honeN]
    simp [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.app,
      SheafOfModules.unitToPushforwardObjUnit, ModuleCat.homMk]
    exact map_one (π.app W.1).hom
  · -- multiplication
    intro W m n ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := DirectSum.mem_summand.mp hx
    obtain ⟨b, rfl⟩ := DirectSum.mem_summand.mp hy
    have hcast_eq_gen : ∀ {M M' : Y.Modules} (h : M = M') (U : Y.Opens) (x : Γ(M, U)),
        (LinearEquiv.cast (R := Γ(Y, U)) (M := fun M : Y.Modules => Γ(M, U)) h) x =
        ((eqToHom h).app U) x := by
      intro M M' h U x
      cases h
      rfl
    have htmul_cast : ∀ (A' : QuasiCoherentGradedAlgebra Y) (hA' : A'.obj.X = N) (U : Y.Opens)
        (a : Γ(A'.obj.X m, U)) (b : Γ(A'.obj.X n, U)),
        (LinearEquiv.cast (R := Γ(Y, U)) (M := fun M : Y.Modules => Γ(M, U))
          (congrArg₂ (· ⊗ ·) (congrFun hA' n) (congrFun hA' m)))
          (tmulRight (A'.obj.X n) a b) =
        tmulRight (N n)
          ((LinearEquiv.cast (R := Γ(Y, U)) (M := fun M : Y.Modules => Γ(M, U))
            (congrFun hA' m)) a)
          ((LinearEquiv.cast (R := Γ(Y, U)) (M := fun M : Y.Modules => Γ(M, U))
            (congrFun hA' n)) b) := by
      intro A' hA' U a b
      subst hA'
      rfl
    have hmulA : A.obj.toMon.mul n m =
        eqToHom (by rw [CategoryTheory.CommMon.toMon_X,
          TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.ofHomogeneous_obj_X]) ≫
          mulN n m ≫ eqToHom (congrFun hA (n + m)).symm :=
      TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.mul_ofHomogeneous _ _ _ _ _ _ _ n m
    have hmul_app_cast : ∀ z : Γ(A.obj.toMon.X n ⊗ A.obj.toMon.X m, W.1),
        (LinearEquiv.cast (R := Γ(Y, W.1)) (M := fun M : Y.Modules => Γ(M, W.1))
          ((congrFun (CategoryTheory.CommMon.toMon_X A.obj) (n + m)).trans
            (congrFun hA (n + m)))) ((A.obj.toMon.mul n m).app W.1 z) =
        (mulN n m).app W.1
          ((LinearEquiv.cast (R := Γ(Y, W.1)) (M := fun M : Y.Modules => Γ(M, W.1))
            (congrArg₂ (· ⊗ ·) (congrFun hA n) (congrFun hA m))) z) := by
      intro z
      have happ3 : ((A.obj.toMon.mul n m).app W.1) z =
          ((eqToHom (congrFun hA (n + m)).symm).app W.1)
            ((mulN n m).app W.1
              (((eqToHom (congrArg₂ (· ⊗ ·) (congrFun hA n) (congrFun hA m))).app
                  W.1) z)) := by
        rw [hmulA]
        simp only [Scheme.Modules.Hom.comp_app, hom_comp]
        rfl
      rw [happ3, ← hcast_eq_gen (congrFun hA (n + m)).symm W.1,
        ← hcast_eq_gen (congrArg₂ (· ⊗ ·) (congrFun hA n) (congrFun hA m)) W.1 z]
      calc (LinearEquiv.cast (R := Γ(Y, W.1)) (M := fun M : Y.Modules => Γ(M, W.1))
            ((congrFun (CategoryTheory.CommMon.toMon_X A.obj) (n + m)).trans
              (congrFun hA (n + m))))
            ((LinearEquiv.cast (R := Γ(Y, W.1)) (M := fun M : Y.Modules => Γ(M, W.1))
              (congrFun hA (n + m)).symm)
              ((mulN n m).app W.1
                ((LinearEquiv.cast (R := Γ(Y, W.1)) (M := fun M : Y.Modules => Γ(M, W.1))
                  (congrArg₂ (· ⊗ ·) (congrFun hA n) (congrFun hA m))) z)))
          = (LinearEquiv.cast (R := Γ(Y, W.1)) (M := fun M : Y.Modules => Γ(M, W.1))
              (congrFun hA (n + m)))
              ((LinearEquiv.cast (R := Γ(Y, W.1)) (M := fun M : Y.Modules => Γ(M, W.1))
                (congrFun (CategoryTheory.CommMon.toMon_X A.obj) (n + m)))
                ((LinearEquiv.cast (R := Γ(Y, W.1)) (M := fun M : Y.Modules => Γ(M, W.1))
                  (congrFun hA (n + m)).symm)
                  ((mulN n m).app W.1
                    ((LinearEquiv.cast (R := Γ(Y, W.1))
                      (M := fun M : Y.Modules => Γ(M, W.1))
                      (congrArg₂ (· ⊗ ·) (congrFun hA n) (congrFun hA m))) z)))) :=
            (LinearEquiv.cast_cast _ _ _).symm
        _ = (LinearEquiv.cast (R := Γ(Y, W.1)) (M := fun M : Y.Modules => Γ(M, W.1))
              (congrFun hA (n + m)))
              ((LinearEquiv.cast (R := Γ(Y, W.1)) (M := fun M : Y.Modules => Γ(M, W.1))
                ((congrFun hA (n + m)).symm.trans
                  (congrFun (CategoryTheory.CommMon.toMon_X A.obj) (n + m))))
                ((mulN n m).app W.1
                  ((LinearEquiv.cast (R := Γ(Y, W.1))
                    (M := fun M : Y.Modules => Γ(M, W.1))
                    (congrArg₂ (· ⊗ ·) (congrFun hA n) (congrFun hA m))) z))) := by
            congr 1
        _ = (mulN n m).app W.1
              ((LinearEquiv.cast (R := Γ(Y, W.1)) (M := fun M : Y.Modules => Γ(M, W.1))
                (congrArg₂ (· ⊗ ·) (congrFun hA n) (congrFun hA m))) z) := by
            rw [LinearEquiv.cast_cast, LinearEquiv.cast_congr _ rfl,
              LinearEquiv.cast_refl_apply]
    rw [hS, hS, hS]
    show (incl (n + m)).app W.1
        ((LinearEquiv.cast (R := Γ(Y, W.1)) (M := fun M : Y.Modules => Γ(M, W.1))
          (congrFun hA (n + m))) (DirectSum.component Γ(Y, W.1) ℕ
            (fun n => Γ(A.obj.X n, W.1)) (n + m)
            ((DirectSum.of _ n b) * (DirectSum.of _ m a)))) =
      (TauCeti.tensorPowAddIso L.obj m n).hom.app (π ⁻¹ᵁ W.1)
        (tmulRight (TauCeti.tensorPow L.obj m)
          ((incl n).app W.1
            ((LinearEquiv.cast (R := Γ(Y, W.1)) (M := fun M : Y.Modules => Γ(M, W.1))
              (congrFun hA n)) (DirectSum.component Γ(Y, W.1) ℕ
                (fun n => Γ(A.obj.X n, W.1)) n (DirectSum.of _ n b))))
          ((incl m).app W.1
            ((LinearEquiv.cast (R := Γ(Y, W.1)) (M := fun M : Y.Modules => Γ(M, W.1))
              (congrFun hA m)) (DirectSum.component Γ(Y, W.1) ℕ
                (fun n => Γ(A.obj.X n, W.1)) m (DirectSum.of _ m a)))))
    rw [DirectSum.of_mul_of, ← DirectSum.apply_eq_component,
      DirectSum.of_eq_same, ← DirectSum.apply_eq_component, DirectSum.of_eq_same,
      ← DirectSum.apply_eq_component, DirectSum.of_eq_same,
      CategoryTheory.CommMon.sections_gMul_def]
    have htmul : tmulRight (A.obj.toMon.X n) a b =
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W.1)
          (A.obj.toMon.X n) (A.obj.toMon.X m)) (b ⊗ₜ[Γ(Y, W.1)] a) :=
        Scheme.Modules.tmulRight_apply _ _ _
    rw [← htmul]
    have hcastswap : (LinearEquiv.cast (R := Γ(Y, W.1)) (M := fun M : Y.Modules => Γ(M, W.1))
        (congrFun hA (n + m))) ((A.obj.toMon.mul n m).app W.1
          (tmulRight (A.obj.toMon.X n) a b)) =
      (LinearEquiv.cast (R := Γ(Y, W.1)) (M := fun M : Y.Modules => Γ(M, W.1))
        ((congrFun (CategoryTheory.CommMon.toMon_X A.obj) (n + m)).trans
          (congrFun hA (n + m)))) ((A.obj.toMon.mul n m).app W.1
          (tmulRight (A.obj.toMon.X n) a b)) :=
      LinearEquiv.cast_congr _ _ _
    refine (congrArg (fun k => (incl (n + m)).app W.1 k)
      ((hcastswap.trans (hmul_app_cast _)).trans
        (congrArg (fun k => (mulN n m).app W.1 k) (htmul_cast A hA W.1 a b)))).trans ?_
    exact inclusion_mul_tmulRight π L m n (incl n) (incl m) (incl (n + m)) (mulN n m)
      (hmulN n m) W.1 _ _

end HodgeAtoms
