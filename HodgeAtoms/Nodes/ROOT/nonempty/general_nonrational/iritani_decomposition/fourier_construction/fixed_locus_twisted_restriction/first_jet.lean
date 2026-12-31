module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.api
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

public section
open CategoryTheory AlgebraicGeometry Limits Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms

/-- The first jet of a split augmentation embeds its quotient by
the square of the augmentation ideal into a split square-zero extension. -/
theorem bigJFixed_first_jet {K R : Type} [Field K] [CommRing R] [Algebra K R]
    (ε : R →ₐ[K] K) :
    ∃ N : ModuleCat.{0} K,
      letI : Module (MulOpposite K) N := Module.compHom N (RingEquiv.toOpposite K).symm.toRingHom
      letI : IsCentralScalar K N := ⟨fun _ _ => rfl⟩
      ∃ j : R →+* TrivSqZeroExt K N, (∀ x, (j x).fst = ε x) ∧
        (∀ a, j (algebraMap K R a) = TrivSqZeroExt.inl a) ∧
        ∀ x y, j x = j y → x - y ∈ RingHom.ker ε.toRingHom ^ 2 := by
  let I := RingHom.ker ε.toRingHom
  let Q := R ⧸ I ^ 2
  let π := Ideal.Quotient.mk (I ^ 2)
  let δ (x : R) : Q := π x - algebraMap K Q (ε x)
  have diff (x : R) : x - algebraMap K R (ε x) ∈ I := by
    change ε (x - algebraMap K R (ε x)) = 0
    simp
  have mul (x y : R) : δ x * δ y = 0 := by
    have a := Ideal.mul_mem_mul (diff x) (diff y)
    rw [← pow_two] at a
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr a
    rw [map_mul,map_sub,map_sub] at h
    exact h
  let N := ModuleCat.of K Q
  let : Module (MulOpposite K) N := Module.compHom N (RingEquiv.toOpposite K).symm.toRingHom
  let : IsCentralScalar K N := ⟨fun _ _ => rfl⟩
  let j : R →+* TrivSqZeroExt K N := {
    toFun := fun x => ⟨ε x,δ x⟩
    map_zero' := by apply TrivSqZeroExt.ext; exact map_zero ε; change δ 0 = 0; simp [δ]
    map_one' := by apply TrivSqZeroExt.ext; exact map_one ε; change δ 1 = 0; simp [δ]
    map_add' := by
      intro x y
      apply TrivSqZeroExt.ext
      · exact map_add ε x y
      · change δ (x+y) = δ x + δ y
        simp only [δ,map_add]; ring
    map_mul' := by
      intro x y
      apply TrivSqZeroExt.ext
      · exact map_mul ε x y
      · change δ (x*y) = ε x • δ y + ε y • δ x
        rw [Algebra.smul_def,Algebra.smul_def]
        have a := mul x y
        simp only [δ,map_mul] at a ⊢
        linear_combination a }
  refine ⟨N,j,fun _ => rfl,?_,?_⟩
  · intro a
    apply TrivSqZeroExt.ext
    · exact ε.commutes a
    · change δ (algebraMap K R a) = 0
      unfold δ
      rw [ε.commutes]; exact sub_self _
  · intro x y h
    have e : ε x = ε y := congrArg TrivSqZeroExt.fst h
    have d : δ x = δ y := congrArg TrivSqZeroExt.snd h
    unfold δ at d
    rw [e] at d
    exact Ideal.Quotient.eq.mp (sub_left_inj.mp d)

set_option backward.isDefEq.respectTransparency false in
/-- An automorphism acting trivially on the represented marked line
fixes every relative first-order lift of the marking. -/
theorem bigJFixed_marked_lifts {n : ℕ} (i : Fin n)
    (hG : IsGroupoidValued (markedCurveStack.{0} n))
    (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
    (L : StackFiniteLocallyFreeModule (⟨markedCurveStack.{0} n,hG,hS⟩ : StackInGroupoids))
    (hL : IsPrestableMarkedCotangentRepresentation i hG hS L)
    (R : CommRingCat.{0}) (x : MarkedCurveSections.Family n (Spec R)) :
    let X : (markedCurveStack n).CoGrothendieck := ⟨Spec R,x⟩
    ∀ (t : X ⟶ X), t.base = 𝟙 _ → (∀ a, L.carrier.val.map t.op a = a) →
    let arrow := (MarkedCurveSections.familyHom t.fiber).left.hom ≫
      pullback.fst (MarkedCurveSections.familyOf x).space.hom.hom (AlgSpace.ofScheme.map t.base).hom
    ∀ (N : ModuleCat.{0} R),
      letI : Module (MulOpposite R) N := Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
      letI : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
      ∀ v : markedCurveInfinitesimalLifts (MarkedCurveSections.familyOf x) i N,
        arrow.app (op (Spec (.of (TrivSqZeroExt R N)))) v.val = v.val := by
  intro X t ht h arrow N v
  let : Module (MulOpposite R) N := Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  let : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  obtain ⟨_,e,he⟩ := (isPrestableMarkedCotangentRepresentation_iff i hG hS).mp hL
  obtain ⟨ω,rfl⟩ := (e R x N).surjective v
  have a := he (𝟙 R) x x t (ht.trans (Spec.map_id _).symm) N N
    (RingHom.id _) (fun _ => rfl) (fun _ => rfl) ω ω (fun b => by rw [h]; rfl)
  have gid : Spec.map (CommRingCat.ofHom (RingHom.id (TrivSqZeroExt R N))) = 𝟙 _ := Spec.map_id _
  rw [gid,op_id,CategoryTheory.Functor.map_id] at a
  exact a

end HodgeAtoms
