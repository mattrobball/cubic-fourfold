module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.numerics
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveClosedImmersionFibreHilbert
public import StacksFrontier.AlgebraicGeometry.Curves.LinearSeries
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.HilbertPolynomialFiniteDetermination
import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic
import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DivisorFirstDifference
import StacksFrontier.AlgebraicGeometry.Chow.FirstChernClassTensorPower
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentFinitePresentation
import TauCeti.CategoryTheory.Monoidal.Braided.TensorPow

public section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open Stacks.AlgebraicGeometry Stacks.AlgebraicGeometry.ProjectiveQuot
open Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.BihomogeneousHilbert

/-- Restricting a two-variable polynomial to the line `t ↦ (d t, d t)`. -/
theorem eval_aeval_line (poly : MvPolynomial (Fin 2) ℚ) (d m : ℚ) :
    (MvPolynomial.aeval (fun _ : Fin 2 => Polynomial.C d * Polynomial.X) poly).eval m =
      MvPolynomial.eval ![d * m, d * m] poly := by
  induction poly using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i <;> simp [hp]

/-- The iterated tensor powers of a module isomorphic to a line bundle are its powers. -/
theorem nonempty_tensorPowSucc_iso {X : Scheme.{u}} (N : X.Modules) (M : InvertibleSheaf X)
    (e : M.obj ≅ N) (n : ℕ) :
    Nonempty (tensorPowSucc N n ≅ (TauCeti.tensorPow M n).obj) := by
  let S : X.Modules ⥤ X.Modules ⥤ X.Modules :=
    Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf
        (forget₂ CommRingCat RingCat) X.ringCatSheaf.property⟩
  have bridge : ∀ A B : X.Modules, (S.obj A).obj B ≅ A ⊗ B := fun A B =>
    Stacks.SheafOfModules.Tensor.sheafTensorObjIso _ A B ≪≫
      (SheafOfModules.tensorUnderlyingIso A B).symm
  induction n with
  | zero => exact ⟨eqToIso (InvertibleSheaf.tensorPow_obj M 0).symm⟩
  | succ n ih =>
    obtain ⟨ih⟩ := ih
    have hstep : tensorPowSucc N (n + 1) = (S.obj (tensorPowSucc N n)).obj N := rfl
    refine ⟨?_⟩
    rw [hstep]
    refine (S.obj (tensorPowSucc N n)).mapIso e.symm ≪≫ ?_
    refine (S.mapIso (ih ≪≫ eqToIso (InvertibleSheaf.tensorPow_obj M n))).app M.obj ≪≫ ?_
    refine bridge (TauCeti.tensorPow M.obj n) M.obj ≪≫ ?_
    exact TauCeti.tensorPowSuccIso M.obj n ≪≫
      eqToIso (InvertibleSheaf.tensorPow_obj M (n + 1)).symm

/-- The `m`th power of the pullback of `(A ⊗ B)^{⊗d}` is `A^{⊗dm} ⊗ B^{⊗dm}` pulled back. -/
theorem nonempty_tensorPow_pullback_tensorPow_iso {Y X : Scheme.{u}} (e : Y ⟶ X)
    (A B : InvertibleSheaf X) (d m : ℕ) :
    Nonempty ((TauCeti.tensorPow ((InvertibleSheaf.pullback e).obj
        (TauCeti.tensorPow (InvertibleSheaf.tensorProduct A B) d)) m).obj ≅
      (InvertibleSheaf.tensorProduct
        (TauCeti.tensorPow ((InvertibleSheaf.pullback e).obj A) (d * m))
        (TauCeti.tensorPow ((InvertibleSheaf.pullback e).obj B) (d * m))).obj) := by
  have hPow : ∀ {P Q : Y.Modules} (_ : P ≅ Q) (k : ℕ),
      Nonempty (TauCeti.tensorPow P k ≅ TauCeti.tensorPow Q k) := fun f k =>
    ⟨⟨TauCeti.tensorPowMap f.hom k, TauCeti.tensorPowMap f.inv k,
      by rw [← TauCeti.tensorPowMap_comp, Iso.hom_inv_id, TauCeti.tensorPowMap_id],
      by rw [← TauCeti.tensorPowMap_comp, Iso.inv_hom_id, TauCeti.tensorPowMap_id]⟩⟩
  set A' := (InvertibleSheaf.pullback e).obj A with hA'
  set B' := (InvertibleSheaf.pullback e).obj B with hB'
  set M := (InvertibleSheaf.pullback e).obj
    (TauCeti.tensorPow (InvertibleSheaf.tensorProduct A B) d) with hM
  have h0 : ((InvertibleSheaf.pullback e).obj (InvertibleSheaf.tensorProduct A B)).obj ≅
      (A'.obj ⊗ B'.obj : Y.Modules) :=
    (ObjectProperty.ι _).mapIso (InvertibleSheaf.pullbackTensorProductIso e A B) ≪≫
      InvertibleSheaf.tensorProductObjIso A' B'
  obtain ⟨h0'⟩ := hPow h0 d
  have h1 : M.obj ≅ TauCeti.tensorPow (A'.obj ⊗ B'.obj : Y.Modules) d :=
    (ObjectProperty.ι _).mapIso ((InvertibleSheaf.pullback e).mapTensorPowIso
        (InvertibleSheaf.tensorProduct A B) d) ≪≫
      eqToIso (InvertibleSheaf.tensorPow_obj _ d) ≪≫ h0'
  obtain ⟨h1'⟩ := hPow h1 m
  have h2 : TauCeti.tensorPow A'.obj (d * m) ≅ (TauCeti.tensorPow A' (d * m)).obj :=
    eqToIso (InvertibleSheaf.tensorPow_obj A' (d * m)).symm
  have h3 : TauCeti.tensorPow B'.obj (d * m) ≅ (TauCeti.tensorPow B' (d * m)).obj :=
    eqToIso (InvertibleSheaf.tensorPow_obj B' (d * m)).symm
  exact ⟨eqToIso (InvertibleSheaf.tensorPow_obj M m) ≪≫ h1' ≪≫
    TauCeti.tensorPowMulIso (A'.obj ⊗ B'.obj : Y.Modules) d m ≪≫
    TauCeti.tensorPowTensorIso A'.obj B'.obj (d * m) ≪≫ tensorIso h2 h3 ≪≫
    (InvertibleSheaf.tensorProductObjIso _ _).symm⟩

/-- **Membership in the Hilbert scheme.** If `Z_K ⊆ X` has bihomogeneous Hilbert polynomial
`poly` for `A`, `B`, and `X ⊆ ℙⁿ_K` with `(A ⊗ B)^{⊗d} ≅ 𝒪(1)|_X`, then `Z_K ⊆ ℙⁿ_K` has
Hilbert polynomial `t ↦ poly(dt, dt)`. -/
theorem hasFibreHilbertPolynomial_pushforward_unit (K : Type u) [Field K] {ZK X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsGrothendieckProjective (X ↘ Spec (.of K))]
    [IsProper (X ↘ Spec (.of K))] (e : ZK ⟶ X) [IsClosedImmersion e] {n : ℕ}
    (ι : X ⟶ projectiveSpaceOver n (Spec (.of K))) [IsClosedImmersion ι]
    (hι : ι ≫ (projectiveSpaceOver n (Spec (.of K)) ↘ Spec (.of K)) = X ↘ Spec (.of K))
    (A B : InvertibleSheaf X) (d : ℕ)
    (hO : (TauCeti.tensorPow (InvertibleSheaf.tensorProduct A B) d).obj ≅
      (Scheme.Modules.pullback ι).obj
        (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n (Spec (.of K))))
    (poly : MvPolynomial (Fin 2) ℚ)
    (h : HodgeAtoms.HasBihomogeneousHilbertPolynomial K X
      ((Scheme.Modules.pushforward e).obj (SheafOfModules.unit ZK.ringCatSheaf)) A B poly) :
    HasFibreHilbertPolynomial
      (MvPolynomial.aeval (fun _ : Fin 2 => Polynomial.C (d : ℚ) * Polynomial.X) poly)
      ((Scheme.Modules.pushforward (e ≫ ι)).obj (Stacks.Ample.unitModule ZK)) := by
  set p := X ↘ Spec (.of K) with hp
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsLocallyNoetherian ZK := LocallyOfFiniteType.isLocallyNoetherian e
  have : IsProper (e ≫ p) := inferInstance
  have hP : IsProper (projectiveSpaceOver n (Spec (.of K)) ↘ Spec (.of K)) :=
    isProper_projectiveSpaceOver n _
  have : IsLocallyNoetherian (projectiveSpaceOver n (Spec (.of K))) :=
    LocallyOfFiniteType.isLocallyNoetherian
      (projectiveSpaceOver n (Spec (.of K)) ↘ Spec (.of K))
  have : Stacks.Root.SheafOfModules.IsCoherent (SheafOfModules.unit ZK.ringCatSheaf) :=
    Stacks.AlgebraicGeometry.CoherentTFAE.isCoherent_unit ZK
  have : Stacks.Root.SheafOfModules.IsCoherent
      ((Scheme.Modules.pushforward e).obj (SheafOfModules.unit ZK.ringCatSheaf)) :=
    Stacks.AlgebraicGeometry.isCoherent_pushforward_of_isClosedImmersion e _
  have : Stacks.Root.SheafOfModules.IsCoherent (Stacks.Ample.unitModule ZK) :=
    Stacks.AlgebraicGeometry.CoherentTFAE.isCoherent_unit ZK
  have hcoh : Stacks.Root.SheafOfModules.IsCoherent
      ((Scheme.Modules.pushforward (e ≫ ι)).obj (Stacks.Ample.unitModule ZK)) :=
    Stacks.AlgebraicGeometry.isCoherent_pushforward_of_isClosedImmersion (e ≫ ι) _
  have hfpF : ((Scheme.Modules.pushforward (e ≫ ι)).obj
      (Stacks.Ample.unitModule ZK)).IsFinitePresentation :=
    Stacks.isFinitePresentation_of_isCoherent _
  set T₁ := Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n (Spec (.of K))
    with hT₁
  set N := (Scheme.Modules.pullback (e ≫ ι)).obj T₁ with hN
  set M := (InvertibleSheaf.pullback e).obj
    (TauCeti.tensorPow (InvertibleSheaf.tensorProduct A B) d) with hM
  have eMN : M.obj ≅ N :=
    eqToIso (InvertibleSheaf.pullback_obj_obj e _) ≪≫
      (Scheme.Modules.pullback e).mapIso hO ≪≫ (Scheme.Modules.pullbackComp e ι).app T₁
  have : Stacks.Ample.IsInvertibleModule ZK N := by infer_instance
  haveI : ((Scheme.Modules.pushforward (e ≫ ι)).obj
      (Stacks.Ample.unitModule ZK)).IsFinitePresentation := hfpF
  intro t
  haveI hc : Stacks.Root.SheafOfModules.IsCoherent
      (fibre t ((Scheme.Modules.pushforward (e ≫ ι)).obj (Stacks.Ample.unitModule ZK))) :=
    isCoherent_fibre t _
  refine Exists.intro (isCoherent_fibre t ((Scheme.Modules.pushforward (e ≫ ι)).obj
      (Stacks.Ample.unitModule ZK))) ?_
  intro k
  obtain ⟨P, hPol⟩ := exists_polynomial_eval_eq_hilbertPolynomial _ n
    (fibre t ((Scheme.Modules.pushforward (e ≫ ι)).obj (Stacks.Ample.unitModule ZK)))
  have hPQ : P =
      MvPolynomial.aeval (fun _ : Fin 2 => Polynomial.C (d : ℚ) * Polynomial.X) poly := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono
      (s := Set.range (Nat.cast : ℕ → ℚ)) ?_
      (Set.infinite_range_of_injective Nat.cast_injective))
    rintro _ ⟨m, rfl⟩
    have h1 := fibreHilbert_pushforward_unitModule_eq_eulerSum K (Iso.refl _) (e ≫ ι) t
      (m : ℤ)
    have hg : ((e ≫ ι) ≫ (projectiveSpaceOver n (Spec (.of K)) ↘ Spec (.of K))) ≫
        (Iso.refl (Spec (CommRingCat.of K))).hom = e ≫ p := by
      rw [Iso.refl_hom, Category.comp_id, Category.assoc, hι]
    rw [hg] at h1
    set L := (InvertibleSheaf.tensorProduct
      (TauCeti.tensorPow ((InvertibleSheaf.pullback e).obj A) (d * m))
      (TauCeti.tensorPow ((InvertibleSheaf.pullback e).obj B) (d * m))) with hL
    have : Stacks.Root.SheafOfModules.IsCoherent L.obj := by
      have := stacksIsInvertibleInvertibleSheafObj ZK L
      exact SheafOfModules.isCoherent_of_isInvertible K (e ≫ p) L.obj
    obtain ⟨c₁⟩ := nonempty_tensorPowSucc_iso N M eMN m
    obtain ⟨c₂⟩ := nonempty_tensorPow_pullback_tensorPow_iso e A B d m
    have c : Stacks.Ample.tensorPowModule ZK N (m : ℤ) ≅ L.obj :=
      (tensorPowSuccIsoTensorPowModule N m).symm ≪≫ c₁ ≪≫ c₂
    have : Stacks.Root.SheafOfModules.IsCoherent (Stacks.Ample.tensorPowModule ZK N (m : ℤ)) :=
      haveI := Stacks.Chow.isInvertible_tensorPowModule (X := ZK) N (m : ℤ)
      SheafOfModules.isCoherent_of_isInvertible K (e ≫ p) _
    have h2 : eulerSum K (e ≫ p) (Stacks.Ample.tensorPowModule ZK N (m : ℤ)) =
        eulerCharacteristic K (e ≫ p) L.obj :=
      eulerCharacteristic_eq_of_iso K (e ≫ p) c
    have hup : Stacks.Root.SheafOfModules.IsCoherent (twistedSheaf
        ((Scheme.Modules.pushforward e).obj (SheafOfModules.unit ZK.ringCatSheaf))
        ![A.obj, B.obj] ![((d * m : ℕ) : ℤ), ((d * m : ℕ) : ℤ)]) :=
      twistedSheaf_isCoherent _ _ _
    have h3 := eulerCharacteristic_twistedSheaf_pushforward_unit K e p A B (d * m) (d * m) hup
    have h4 := (hasBihomogeneousHilbertPolynomial_iff_forall_twistedEuler K X _ A B poly).mp h
      ![((d * m : ℕ) : ℤ), ((d * m : ℕ) : ℤ)]
    have hfun : (fun j => ((![((d * m : ℕ) : ℤ), ((d * m : ℕ) : ℤ)] j : ℤ) : ℚ)) =
        ![(d : ℚ) * (m : ℚ), (d : ℚ) * (m : ℚ)] := by
      funext j
      fin_cases j <;> simp
    rw [hfun] at h4
    have h5 := hPol (m : ℤ)
    rw [Int.cast_natCast] at h5
    change (P.eval (m : ℚ)) = _
    rw [← h5, eval_aeval_line, h4]
    exact_mod_cast h1.trans (h2.trans h3.symm)
  rw [hPol, hPQ]

end HodgeAtoms.BihomogeneousHilbert
