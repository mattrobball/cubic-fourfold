module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.graded_functional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_pasting
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_functionalSquare {U P T : Scheme.{0}} [IsAffine P]
    (i : U ⟶ P) [AlgebraicGeometry.IsClosedImmersion i] (r : T ⟶ U) :
    let I := i.ker.ideal ⟨⊤,isAffineOpen_top P⟩
    ∀ w : I.AssociatedGraded →+* Γ(T, ⊤),
      w.comp (algebraMap Γ(P, ⊤) _) = (r ≫ i).appTop.hom →
      ∃ u : Γ(i.conormal.obj, ⊤) →ₛₗ[r.appTop.hom] Γ(T, ⊤),
        ∀ {V Q : Scheme.{0}} [IsAffine Q] (j : V ⟶ Q) [AlgebraicGeometry.IsClosedImmersion j]
          (a : P ⟶ Q) (b : U ⟶ V) (sq : i ≫ a = b ≫ j) (x : Γ(j.ker.sheaf, ⊤)),
          let z : Γ(P, ⊤) := a.appTop (Scheme.Modules.Hom.app j.ker.sheafι ⊤ x)
          ∃ hz : z ∈ I ^ 1,
            u (Scheme.Modules.Hom.app (conormalSquareMap sq) ⊤
              (b.pullbackSections j.conormal.obj ⊤
                (Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
                  (j.pullbackSections j.ker.sheaf ⊤ x)))) =
              w (Ideal.AssociatedGraded.mk I 1 ⟨z,hz⟩) := by
  intro I w hw
  obtain ⟨u,hu⟩ := regularSpecialization_gradedFunctional i r w hw
  refine ⟨u,?_⟩
  intro V Q _ j _ a b sq x z
  let t : Γ(Q, ⊤) := Scheme.Modules.Hom.app j.ker.sheafι ⊤ x
  have ht : t ∈ RingHom.ker j.appTop.hom := by
    rw [j.ker_appTop_eq_ideal_ker,← j.ker.sections_eq_ideal]
    exact j.ker.sheafι_app_mem ⊤ x
  have hz : z ∈ I := by
    unfold I
    rw [← i.ker_appTop_eq_ideal_ker]
    change (i ≫ a).appTop t = 0
    rw [sq]
    change b.appTop (j.appTop t) = 0
    rw [show j.appTop t = 0 from ht,map_zero]
  let y := i.ker.sectionMk z ((i.ker.sections_eq_ideal ⟨⊤,isAffineOpen_top P⟩).ge hz)
  have he : Scheme.Modules.Hom.app i.ker.sheafι ⊤ y = a.appLE ⊤ ⊤ le_rfl t := by
    unfold y
    rw [Scheme.IdealSheafData.sheafι_app_sectionMk]
    change a.appTop t = _
    simp [Scheme.Hom.appLE,Scheme.Hom.appTop]
  have e := HodgeAtoms.conormalSquareMap_app_class sq ⊤ ⊤ le_rfl x y he le_rfl
  refine ⟨by simpa using hz,?_⟩
  refine (congrArg u e).trans ?_
  exact (congrArg (fun t => u (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤ t))
    (i.pullbackSectionsLE_self i.ker.sheaf ⊤ y)).trans (hu ⟨z,hz⟩)
end HodgeAtoms.Stack
