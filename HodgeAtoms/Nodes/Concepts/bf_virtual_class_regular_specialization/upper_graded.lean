module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.graded_cotangent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.affine_diagonal_local
import StacksFrontier.AlgebraicGeometry.Groupoids.IdealSheafComap

public section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "IT" j:arg => (Scheme.IdealSheafData.ideal (Scheme.Hom.ker j) ⟨⊤, isAffineOpen_top _⟩)

/-- On a finite family of generators the affine cone admits exactly
the tuples of values realized by graded algebra maps. -/
theorem regularSpecialization_gradedPointValues {Z Q : Scheme.{0}} [IsAffine Q] (j : Z ⟶ Q)
    [IsClosedImmersion j] (T : Over Z) {n : ℕ} (x : Fin n → ↥((IT j) ^ 1))
    (m : Fin n → Γ(T.left, ⊤)) :
    let sec := fun x : ↥((IT j) ^ 1) => j.ker.sectionMk (x : Γ(Q, ⊤))
      ((Scheme.IdealSheafData.sections_eq_ideal j.ker ⟨⊤, isAffineOpen_top Q⟩).ge
        ((pow_one (IT j)).le x.property))
    (∃ c : T ⟶ Over.mk j.normalConeToBase, ∀ k,
      normalConeSectionValue j T c (Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
        (j.pullbackSections j.ker.sheaf ⊤ (sec (x k)))) = m k) ↔
    ∃ ρ : (IT j).AssociatedGraded →+* Γ(T.left, ⊤),
      (∀ b : Γ(Q, ⊤), ρ (algebraMap _ _ b) = (T.hom ≫ j).appTop b) ∧
      ∀ k, ρ (Ideal.AssociatedGraded.mk _ 1 (x k)) = m k := by
  intro sec
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨ρ, hρ, H⟩ := (regularSpecialization_gradedPoints j T
      (fun y => normalConeSectionValue j T c (Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
        (j.pullbackSections j.ker.sheaf ⊤ (sec y))))).mp ⟨c, fun _ => rfl⟩
    exact ⟨ρ, hρ, fun k => (H (x k)).trans (hc k)⟩
  · rintro ⟨ρ, hρ, H⟩
    obtain ⟨c, hc⟩ := (regularSpecialization_gradedPoints j T
      (fun y => ρ (Ideal.AssociatedGraded.mk _ 1 y))).mpr ⟨ρ, hρ, fun _ => rfl⟩
    exact ⟨c, fun k => (hc (x k)).trans (H k)⟩

variable {U Z P Q : Scheme.{0}} [IsAffine P] [IsAffine Q]
  {i : U ⟶ P} {j : Z ⟶ Q} [IsClosedImmersion i] [IsClosedImmersion j]
  {g : Z ⟶ U} {r : Q ⟶ P}

set_option backward.isDefEq.respectTransparency false in
/-- The conormal comparison sends the class of an ideal section to the
class of the image section in the upper ideal. -/
theorem regularSpecialization_upperGenerators (sq : IsPullback j g r i)
    (x : IT i) (y : ↥((IT j) ^ 1)) (hy : y.val = r.appTop x.val) :
    let a := i.ker.sectionMk x.val
      ((Scheme.IdealSheafData.sections_eq_ideal i.ker ⟨⊤, isAffineOpen_top P⟩).ge x.property)
    let b := j.ker.sectionMk y.val
      ((Scheme.IdealSheafData.sections_eq_ideal j.ker ⟨⊤, isAffineOpen_top Q⟩).ge
        ((pow_one (IT j)).le y.property))
    (conormalCartesianMap sq).app ⊤ (g.pullbackSections i.conormal.obj ⊤
      (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤ (i.pullbackSections i.ker.sheaf ⊤ a))) =
        Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤ (j.pullbackSections j.ker.sheaf ⊤ b) := by
  intro a b
  obtain ⟨c, hc, H⟩ := conormalCartesianMap_app_pullbackSectionsLE_cart sq ⊤ a
  have he : c = b := by
    apply j.ker.sheafι_app_injective ⊤
    rw [Scheme.Hom.appLE_eq_app] at hc
    refine hc.trans ?_
    dsimp only [a, b]
    rw [Scheme.IdealSheafData.sheafι_app_sectionMk, Scheme.IdealSheafData.sheafι_app_sectionMk]
    exact hy.symm
  have h := H ⊤ le_rfl le_rfl
  simp only [Scheme.Hom.pullbackSectionsLE_self, he] at h
  rw [← Scheme.Hom.pullbackSectionsLE_top g, ← Scheme.Hom.pullbackSectionsLE_top j]
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- For a closed ambient base change the upper cone is tested in the
original conormal coordinates by the surjection on associated graded rings. -/
theorem regularSpecialization_upperGraded (sq : IsPullback j g r i) [IsClosedImmersion r] :
    let I := IT i
    let J := IT j
    let R := Γ(P, ⊤) ⧸ I
    ∃ h : I ≤ J.comap r.appTop.hom,
      let ρ := Ideal.AssociatedGraded.map r.appTop.hom h
      letI := @RingHom.toAlgebra R J.AssociatedGraded _ _ (ρ.comp (algebraMap R I.AssociatedGraded))
      ∃ F : I.AssociatedGraded →ₐ[R] J.AssociatedGraded, F.toRingHom = ρ ∧ Function.Surjective F ∧
      ∀ (T : Over Z) [Algebra R Γ(T.left, ⊤)]
        (_ : ∀ b : Γ(P, ⊤), algebraMap R Γ(T.left, ⊤) (Ideal.Quotient.mk I b) =
          (T.hom ≫ g ≫ i).appTop b)
        (e : I.Cotangent → Γ(i.conormal.obj, ⊤))
        (_ : ∀ x : I, e (I.toCotangent x) =
          Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤ (i.pullbackSections i.ker.sheaf ⊤
            (i.ker.sectionMk x.val ((Scheme.IdealSheafData.sections_eq_ideal i.ker
              ⟨⊤, isAffineOpen_top P⟩).ge x.property))))
        {n : ℕ} (u : Fin n → I.Cotangent) (m : Fin n → Γ(T.left, ⊤)),
        (∃ c : T ⟶ Over.mk j.normalConeToBase, ∀ k, normalConeSectionValue j T c
          ((conormalCartesianMap sq).app ⊤ (g.pullbackSections i.conormal.obj ⊤ (e (u k)))) = m k) ↔
        ∃ ν : J.AssociatedGraded →ₐ[R] Γ(T.left, ⊤), ∀ k,
          ν (F (Ideal.AssociatedGraded.ofCotangent I (u k))) = m k := by
  intro I J R
  have hj : J = I.map r.appTop.hom := by
    dsimp only [I, J]
    rw [Scheme.IdealSheafData.ker_eq_comap_of_isPullback i sq,
      Stacks.IdealSheaf.ideal_comap_top_of_isAffine]
  have h := Ideal.map_le_iff_le_comap.mp hj.ge
  let ρ := Ideal.AssociatedGraded.map r.appTop.hom h
  let := @RingHom.toAlgebra R J.AssociatedGraded _ _ (ρ.comp (algebraMap R I.AssociatedGraded))
  let F : I.AssociatedGraded →ₐ[R] J.AssociatedGraded := { ρ with commutes' := fun _ => rfl }
  have hr : Function.Surjective r.appTop.hom := r.app_surjective ⊤ (isAffineOpen_top P)
  refine ⟨h, F, rfl, Ideal.AssociatedGraded.map_surjective hr h hj.le, ?_⟩
  intro T _ ht e he n u m
  choose x hx using fun k => I.toCotangent_surjective (u k)
  let y : Fin n → ↥(J ^ 1) := fun k => ⟨r.appTop (x k).val, (pow_one J).ge (h (x k).property)⟩
  have heval (k : Fin n) : F (Ideal.AssociatedGraded.ofCotangent I (u k)) =
      Ideal.AssociatedGraded.mk J 1 (y k) := by
    rw [← hx k, Ideal.AssociatedGraded.ofCotangent_toCotangent]
    exact Ideal.AssociatedGraded.map_mk r.appTop.hom h _
  have hs (b : Γ(P, ⊤)) : algebraMap R J.AssociatedGraded (Ideal.Quotient.mk I b) =
      algebraMap Γ(Q, ⊤) J.AssociatedGraded (r.appTop b) := by
    change ρ (algebraMap R I.AssociatedGraded _) = _
    rw [Ideal.AssociatedGraded.algebraMap_quotient_mk]
    exact Ideal.AssociatedGraded.map_algebraMap _ h b
  have ht' (b : Γ(P, ⊤)) : algebraMap R Γ(T.left, ⊤) (Ideal.Quotient.mk I b) =
      (T.hom ≫ j).appTop (r.appTop b) := by
    rw [ht, ← sq.w, ← Category.assoc, Scheme.Hom.comp_appTop]
    rfl
  refine Iff.trans ?_ ((regularSpecialization_gradedPointValues j T y m).trans ?_)
  · refine exists_congr fun c => forall_congr' fun k => ?_
    rw [← hx k, he, regularSpecialization_upperGenerators sq (x k) (y k) rfl]
  · constructor
    · rintro ⟨ν, hv, hν⟩
      have hc : ∀ b, ν (algebraMap R J.AssociatedGraded b) = algebraMap R Γ(T.left, ⊤) b := by
        intro b
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [hs, hv, ht']
      refine ⟨{ ν with commutes' := hc }, fun k => ?_⟩
      rw [heval]
      exact hν k
    · rintro ⟨ν, hν⟩
      refine ⟨ν.toRingHom, ?_, fun k => (congrArg ν (heval k).symm).trans (hν k)⟩
      intro b
      obtain ⟨a, rfl⟩ := hr b
      change ν (algebraMap Γ(Q, ⊤) J.AssociatedGraded (r.appTop a)) = _
      rw [← hs, AlgHom.commutes, ht']

end HodgeAtoms.Stack
