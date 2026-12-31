module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_form
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.ordinary_cover
import Mathlib.RingTheory.Finiteness.Projective

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The actual cotangent comparison on a smooth ambient chart lifts on a finite list
of equations to a semilinear map from the ambient Kähler differentials. -/
theorem coneSpecialization_frameDifferential {k : Type} [CommRing k]
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p) [IsClosedImmersion c.i] [IsAffine c.U] [IsAffine c.P]
    (M : c.U.Modules) [M.IsQuasicoherent] (d : c.i.conormal.obj ⟶ M)
    (hd : IsChartCotangentDifferential hS a c M d)
    (h : StackInGroupoids.Hom S (schemeStack (Spec (.of k))))
    (b : c.P ⟶ Spec (.of k)) (hb : c.toTarget.vcomp h = schemeStackMap b)
    [Algebra k Γ(c.P, ⊤)] [Algebra.Smooth k Γ(c.P, ⊤)]
    (ha : ∀ x, algebraMap k Γ(c.P, ⊤) x = b.appTop ((Scheme.ΓSpecIso (.of k)).inv x))
    [Module.Finite Γ(c.U, ⊤) Γ(M, ⊤)] [Module.Projective Γ(c.U, ⊤) Γ(M, ⊤)]
    {n : ℕ} (x : Fin n → Γ(c.i.ker.sheaf, ⊤)) :
    ∃ v : KaehlerDifferential k Γ(c.P, ⊤) →ₛₗ[c.i.appTop.hom] Γ(M, ⊤), ∀ j,
      v (KaehlerDifferential.D k Γ(c.P, ⊤) (c.i.ker.sheafι.app ⊤ (x j))) =
        Scheme.Modules.Hom.app d ⊤ (Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.inv ⊤
          (c.i.pullbackSections c.i.ker.sheaf ⊤ (x j))) := by
  let γ : Fin n → c.i.ker.ideal ⟨⊤, isAffineOpen_top c.P⟩ := fun j =>
    ⟨c.i.ker.sheafι.app ⊤ (x j), (c.i.ker.sections_eq_ideal ⟨⊤, isAffineOpen_top c.P⟩).le
      (c.i.ker.sheafι_app_mem ⊤ (x j))⟩
  obtain ⟨m,F,G,_,_,hFG⟩ := Module.Finite.exists_comp_eq_id_of_projective Γ(c.U, ⊤) Γ(M, ⊤)
  choose v hv using fun i : Fin m =>
    coneSpecialization_frameForm hS a c M d hd h b hb ha γ ((LinearMap.proj i).comp G)
  let l : KaehlerDifferential k Γ(c.P, ⊤) →ₛₗ[c.i.appTop.hom] (Fin m → Γ(c.U, ⊤)) :=
    { toFun := fun z i => v i z
      map_add' := fun x y => funext fun i => (v i).map_add x y
      map_smul' := fun r z => funext fun i => (v i).map_smulₛₗ r z }
  refine ⟨F.comp l, fun j => ?_⟩
  let y := Scheme.Modules.Hom.app d ⊤ (Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.inv ⊤
    (c.i.pullbackSections c.i.ker.sheaf ⊤ (x j)))
  have he : l (KaehlerDifferential.D k Γ(c.P, ⊤) (c.i.ker.sheafι.app ⊤ (x j))) = G y := by
    funext i
    have hi := hv i j
    simp only [γ, Scheme.IdealSheafData.sectionMk_sheafι_app] at hi
    exact hi
  rw [LinearMap.comp_apply, he]
  exact DFunLike.congr_fun hFG y

end HodgeAtoms.Stack
