module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.stabilized_algebra
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.stabilized_lift
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_equation
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_equation
import Mathlib.Tactic.Abel

public section
open scoped TensorProduct

namespace HodgeAtoms.Stack

/-- A translation-invariant closed subcone is tested by the composite of
the original stabilized embedding with its quotient map on functions. -/
theorem regularSpecialization_upperLiftTest
    {R A B D N H L : Type*} [CommRing R] [CommRing H] [CommRing L] [Algebra R H] [Algebra R L]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup D] [AddCommGroup N]
    [Module R A] [Module R B] [Module R D] [Module R N]
    (j : N →ₗ[R] H) (f : A →ₗ[R] B × N) (g : B × N →ₗ[R] D) (σ : D →ₗ[R] B × N)
    (hz : ∀ a, g (f a) = 0) (hs : g.comp σ = LinearMap.id)
    (hep : Function.Surjective (f.coprod σ))
    (F : SymmetricAlgebra R (A × D) →ₐ[R] (SymmetricAlgebra R B ⊗[R] H))
    (hF : Function.Surjective F)
    (hι : ∀ x, F (SymmetricAlgebra.ι _ _ x) =
      SymmetricAlgebra.ι _ B (f.coprod σ x).1 ⊗ₜ[R] (1 : H) +
      (1 : SymmetricAlgebra R B) ⊗ₜ[R] j (f.coprod σ x).2)
    (r : H →ₐ[R] L) (hr : Function.Surjective r) :
    let G := (Algebra.TensorProduct.map (AlgHom.id R (SymmetricAlgebra R B)) r).comp F
    Function.Surjective G ∧
    ∀ {M : Type*} [CommRing M] [Algebra R M]
      (_ : ∀ (ν : L →ₐ[R] M) (t : D →ₗ[R] M), ∃ ν' : L →ₐ[R] M,
        ∀ y, ν' (r (j y)) = ν (r (j y)) + t (g (0, y)))
      (m : A →ₗ[R] M) (q : D →ₗ[R] M),
      (∃ (ν : L →ₐ[R] M) (b : B →ₗ[R] M), ∀ a, b (f a).1 + ν (r (j (f a).2)) = m a) ↔
        ∃ h : (SymmetricAlgebra R B ⊗[R] L) →ₐ[R] M,
          h.comp G = SymmetricAlgebra.lift (m.coprod q) := by
  intro G
  refine ⟨(Algebra.TensorProduct.map_surjective (R := R) (S := R)
    (AlgHom.id R (SymmetricAlgebra R B)) r (fun x => ⟨x, rfl⟩) hr).comp hF, ?_⟩
  intro M _ _ stable m q
  let J := r.toLinearMap.comp j
  have hG : ∀ x, G (SymmetricAlgebra.ι _ _ x) =
      SymmetricAlgebra.ι _ B (f.coprod σ x).1 ⊗ₜ[R] (1 : L) +
      (1 : SymmetricAlgebra R B) ⊗ₜ[R] J (f.coprod σ x).2 := by
    intro x
    simp [G, J, hι, Algebra.TensorProduct.map_tmul]
  refine Iff.trans ?_ (stabilizedCone_lift J f σ hep G hG m q)
  let C : Set (B × N →ₗ[R] M) := {l | ∃ ν : L →ₐ[R] M, ∀ y, l (0, y) = ν (J y)}
  have hC : ∀ l ∈ C, ∀ t : D →ₗ[R] M, l + t.comp g ∈ C := by
    rintro l ⟨ν, hν⟩ t
    obtain ⟨ν', hν'⟩ := stable ν t
    exact ⟨ν', fun y => (congrArg (· + t (g (0, y))) (hν y)).trans (hν' y).symm⟩
  refine Iff.trans ?_ (stabilizedConormalPoint_iff f g σ hz hs hep C hC m q)
  constructor
  · rintro ⟨ν, b, h⟩
    refine ⟨b.coprod (ν.toLinearMap.comp J), ⟨ν, ?_⟩, LinearMap.ext h⟩
    intro y
    simp
  · rintro ⟨l, ⟨ν, hν⟩, rfl⟩
    refine ⟨ν, l.comp (LinearMap.inl _ _ _), fun a => ?_⟩
    change l ((f a).1, 0) + ν (J (f a).2) = l (f a)
    rw [← hν, ← map_add]
    simp

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}

variable {X' S' : StackInGroupoids.{0}} {p' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {e : g ≫ p ≅ p' ≫ i}

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate the upper frame in the original dual coordinates using
the degree-one values of its cone algebra. -/
theorem regularSpecialization_upperFrameEquation {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p'}
    {ambient : (W'.P ⟶ W.P) → Prop}
    (sq : RelativeChartSquare (g := g) (i := i) e W W' ambient) {n : ℕ}
    (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
    {N₀ N : StackFiniteLocallyFreeModule X} (δ : N₀.carrier ⟶ N.carrier) (s : Fin n → N.carrier.val.obj (op W.point))
    {x : X'.toSchPseudofunctor.CoGrothendieck} (φ : x ⟶ W'.point)
    (m : N.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map g).obj x))) :
    letI := W'.isClosedImmersion
    let y := (Pseudofunctor.CoGrothendieck.map g).obj x
    let ψ := (Pseudofunctor.CoGrothendieck.map g).map φ ≫ sq.pointMap
    let T := Over.mk (W'.pointBase φ)
    let L := Γ(T.left, ⊤)
    let O := (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj (op y)
    ∀ {R A B H : Type} [CommRing R] [CommRing H] [Algebra R H] [Algebra R L]
      [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
      (u : A →ₗ[R] H) (d : A →ₗ[R] B) (a : Fin n → A) (π : Fin n → A → R)
      (_ : ∀ y, ∑ k, π k y • a k = y)
      (_ : ∀ t : Fin n → L, (∃ z : T ⟶ Over.mk W'.i.normalConeToBase, ∀ k,
          normalConeSectionValue W'.i T z (sq.conormalSection (w k)) = t k) ↔
        ∃ ν : H →ₐ[R] L, ∀ k, ν (u (a k)) = t k)
      (E : N.carrier.val.obj (op y) ≃+ (A →ₗ[R] L))
      (F : N₀.carrier.val.obj (op y) ≃+ (B →ₗ[R] L))
      (_ : ∀ b v, E (δ.val.app (op y) b) v = F b (d v))
      (_ : ∀ (k : Fin n) (r : L) v, E ((show O from r) •
        (show N.carrier.val.obj (op y) from N.carrier.val.map ψ.op (s k))) v =
          r * algebraMap R L (π k v)),
      ConePointEquationAt W' (fun k => sq.conormalSection (w k)) (stackFiniteLocallyFree_pullbackMap g δ)
        (N := stackFiniteLocallyFree_pullback g N) (fun k => N.carrier.val.map sq.pointMap.op (s k)) φ m ↔
        ∃ (ν : H →ₐ[R] L) (b : B →ₗ[R] L), ∀ v, b (d v) + ν (u v) = (-E m) v := by
  let _ := W'.isClosedImmersion
  intro y ψ T L O R A B H _ _ _ _ _ _ _ _ u d a π hr points E F hδ hs
  let t := fun k (r : L) => (show O from r) •
    (show N.carrier.val.obj (op y) from N.carrier.val.map ψ.op (s k))
  have key (z : T ⟶ Over.mk W'.i.normalConeToBase) (ν : H →ₐ[R] L)
      (hz : ∀ k, ν (u (a k)) = normalConeSectionValue W'.i T z (sq.conormalSection (w k)))
      (b : N₀.carrier.val.obj (op y)) :
      δ.val.app (op y) b = -(∑ k, t k (normalConeSectionValue W'.i T z (sq.conormalSection (w k)))) - m ↔
      ∀ v, F b (d v) + ν (u v) = (-E m) v := by
    have eq := regularSpecialization_frameSum a π hr t E.toAddMonoidHom hs (ν.toLinearMap.comp u)
    change E (∑ k, t k (ν (u (a k)))) = ν.toLinearMap.comp u at eq
    simp only [hz] at eq
    rw [← E.injective.eq_iff, map_sub, map_neg, eq, LinearMap.ext_iff]
    refine forall_congr' fun v => ?_
    rw [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.neg_apply, hδ, ← eq_sub_iff_add_eq]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    abel
  refine (regularSpecialization_upperEquation sq w δ s φ m).trans ?_
  constructor
  · rintro ⟨z, b, hb⟩
    obtain ⟨ν, hν⟩ := (points (fun k => normalConeSectionValue W'.i T z (sq.conormalSection (w k)))).mp
      ⟨z, fun _ => rfl⟩
    exact ⟨ν, F b, (key z ν hν b).mp hb⟩
  · rintro ⟨ν, b, hb⟩
    obtain ⟨z, hz⟩ := (points (fun k => ν (u (a k)))).mpr ⟨ν, fun _ => rfl⟩
    obtain ⟨b, rfl⟩ := F.surjective b
    exact ⟨z, b, (key z ν (fun k => (hz k).symm) b).mpr hb⟩

end HodgeAtoms.Stack
