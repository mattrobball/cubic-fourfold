module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.ordinary_tangent
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.tangent_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.affine_diagonal_local

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A functional on sections over an affine scheme extends to sections
on a refinement, with its values on pulled sections unchanged. -/
theorem regularSpecialization_tangentRestriction {U Z T : Scheme.{0}} [IsAffine U]
    (g : Z ⟶ U) (f : T ⟶ Z) (V : U.Modules) [V.IsQuasicoherent]
    (t : Γ(V, ⊤) →ₛₗ[(f ≫ g).appTop.hom] Γ(T, ⊤)) :
    ∃ u : Γ((Scheme.Modules.pullback g).obj V, ⊤) →ₛₗ[f.appTop.hom] Γ(T, ⊤),
      ∀ x, u (g.pullbackSections V ⊤ x) = t x := by
  obtain ⟨v, hv⟩ := regularSpecialization_tangentForm (f ≫ g) V t
  let W := (Scheme.Modules.pullback g).obj V
  let w : (Scheme.Modules.pullback f).obj W ⟶ 𝟙_ T.Modules :=
    (Scheme.Modules.pullbackComp f g).hom.app V ≫ v
  let u : Γ(W, ⊤) →ₛₗ[f.appTop.hom] Γ(T, ⊤) :=
    { toFun := fun x => w.app ⊤ (f.pullbackSections W ⊤ x)
      map_add' := fun x y =>
        (congrArg (w.app ⊤) ((f.pullbackSections W ⊤).map_add x y)).trans (map_add _ _ _)
      map_smul' := fun r x =>
        (congrArg (w.app ⊤) ((f.pullbackSections W ⊤).map_smulₛₗ r x)).trans
          (Scheme.Modules.Hom.app_smul w _ _) }
  refine ⟨u, fun x => ?_⟩
  refine (congrArg (w.app ⊤) (g.pullbackSections_comp V ⊤ f x).symm).trans ?_
  change Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp f g).inv.app V ≫ w) ⊤
    ((f ≫ g).pullbackSections V ⊤ x) = _
  have h : (Scheme.Modules.pullbackComp f g).inv.app V ≫ w = v := by
    unfold w
    rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  rw [h]
  exact hv x

set_option backward.isDefEq.respectTransparency false in
/-- On an affine refinement satisfying the ordinary conormal law, the
chart's tangent correction is given by a derivation on ambient functions. -/
theorem regularSpecialization_chartDerivation
    (R : CommRingCat.{0}) {U P Z Q T : Scheme.{0}} [IsAffine U] [Q.Over (Spec R)]
    {i : U ⟶ P} {j : Z ⟶ Q} [IsClosedImmersion i] [IsClosedImmersion j]
    {g : Z ⟶ U} {r : Q ⟶ P} (sq : IsPullback j g r i)
    (V : U.Modules) [V.IsQuasicoherent] (d : i.conormal.obj ⟶ V)
    (e : (Scheme.Modules.pullback g).obj V ≅ (Scheme.Modules.pullback j).obj (Q.relativeDifferentials R))
    (law : (Scheme.Modules.pullback g).map d ≫ e.hom =
      conormalCartesianMap sq ≫ (existsOrdinaryConormalDifferential (R := R) j).exists.choose)
    (f : T ⟶ Z) (t : Γ(V, ⊤) →ₛₗ[(f ≫ g).appTop.hom] Γ(T, ⊤)) :
    letI : Algebra R Γ(Q, ⊤) := ((Q.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
    letI : Algebra Γ(Q, ⊤) Γ(T, ⊤) := (f ≫ j).appTop.hom.toAlgebra
    letI : Algebra R Γ(T, ⊤) :=
      ((f ≫ j).appTop.hom.comp ((Q.baseRingToStructurePresheaf R).app (op ⊤)).hom).toAlgebra
    ∃ D : Derivation R Γ(Q, ⊤) Γ(T, ⊤), ∀ x : Γ(i.ker.sheaf, ⊤),
      D (r.appTop (i.ker.sheafι.app ⊤ x)) = t (Scheme.Modules.Hom.app d ⊤
        (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
          (i.pullbackSections i.ker.sheaf ⊤ x))) := by
  obtain ⟨u, hu⟩ := regularSpecialization_tangentRestriction g f V t
  let v : Γ((Scheme.Modules.pullback j).obj (Q.relativeDifferentials R), ⊤) →ₛₗ[f.appTop.hom] Γ(T, ⊤) :=
    { toFun := fun x => u (Scheme.Modules.Hom.app e.inv ⊤ x)
      map_add' := fun x y =>
        (congrArg u ((Scheme.Modules.Hom.app e.inv ⊤).hom.map_add x y)).trans (u.map_add _ _)
      map_smul' := fun a x =>
        (congrArg u (Scheme.Modules.Hom.app_smul e.inv a x)).trans (u.map_smulₛₗ _ _) }
  let _ : Algebra R Γ(Q, ⊤) := ((Q.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  let _ : Algebra Γ(Q, ⊤) Γ(T, ⊤) := (f ≫ j).appTop.hom.toAlgebra
  let _ : Algebra R Γ(T, ⊤) :=
    ((f ≫ j).appTop.hom.comp ((Q.baseRingToStructurePresheaf R).app (op ⊤)).hom).toAlgebra
  obtain ⟨D, hD⟩ := regularSpecialization_ordinaryTangent R j f v
  refine ⟨D, fun x => ?_⟩
  obtain ⟨y, hy, H⟩ := conormalCartesianMap_app_pullbackSectionsLE_cart sq ⊤ x
  rw [Scheme.Hom.appLE_eq_app] at hy
  have h := H ⊤ le_rfl le_rfl
  simp only [Scheme.Hom.pullbackSectionsLE_self] at h
  let z := Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
    (i.pullbackSections i.ker.sheaf ⊤ x)
  have hz : (conormalCartesianMap sq).app ⊤ (g.pullbackSections i.conormal.obj ⊤ z) =
      Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤ (j.pullbackSections j.ker.sheaf ⊤ y) := by
    rw [← Scheme.Hom.pullbackSectionsLE_top g, ← Scheme.Hom.pullbackSectionsLE_top j]
    exact h
  have hy' : j.ker.sheafι.app ⊤ y = r.appTop (i.ker.sheafι.app ⊤ x) := hy
  refine (congrArg (fun a : Γ(Q, ⊤) => D a) hy'.symm).trans ((hD y).trans ?_)
  let d' := (existsOrdinaryConormalDifferential (R := R) j).exists.choose
  change u (Scheme.Modules.Hom.app e.inv ⊤ (Scheme.Modules.Hom.app d' ⊤ _)) = _
  rw [← hz]
  have hcomp : conormalCartesianMap sq ≫ d' ≫ e.inv = (Scheme.Modules.pullback g).map d := by
    rw [← Category.assoc, show conormalCartesianMap sq ≫ d' = _ from law.symm,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change u (Scheme.Modules.Hom.app (conormalCartesianMap sq ≫ d' ≫ e.inv) ⊤
    (g.pullbackSections i.conormal.obj ⊤ z)) = _
  rw [hcomp]
  exact (congrArg u (g.pullbackSections_naturality i.conormal.obj ⊤ d z)).trans (hu _)

end HodgeAtoms.Stack
