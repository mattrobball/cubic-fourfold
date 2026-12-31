module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_chart_data.cone_translation
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The quotient coordinates on a closed affine chart give the usual
restriction of functions on every test scheme. -/
theorem regularSpecialization_chartScalars {Z Q : Scheme.{0}} (j : Z ⟶ Q)
    [IsAffine Q] [IsClosedImmersion j] :
    let I := j.ker.ideal ⟨⊤, isAffineOpen_top Q⟩
    ∃ e : (Γ(Q, ⊤) ⧸ I) ≃+* Γ(Z, ⊤),
      (∀ r, e (Ideal.Quotient.mk I r) = j.appTop r) ∧
      ∀ T : Over Z,
        letI := (T.hom.appTop.hom.comp e.toRingHom).toAlgebra
        ∀ r, algebraMap (Γ(Q, ⊤) ⧸ I) Γ(T.left, ⊤) (Ideal.Quotient.mk I r) =
          (T.hom ≫ j).appTop r := by
  intro I
  have hi : I = RingHom.ker j.appTop.hom := j.ker_appTop_eq_ideal_ker.symm
  rw [hi]
  have hs : Function.Surjective j.appTop.hom := j.app_surjective ⊤ (isAffineOpen_top Q)
  refine ⟨j.appTop.hom.quotientKerEquivOfSurjective hs, fun _ => rfl, ?_⟩
  intro T r
  rw [Scheme.Hom.comp_appTop]
  rfl

/-- Smooth differential coordinates are projective also over the
quotient presentation of the ring of the centre. -/
theorem regularSpecialization_coordinateProjective
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p) [IsClosedImmersion c.i] [IsAffine c.U]
    (V : c.U.Modules) [V.IsQuasicoherent]
    (d : c.i.conormal.obj ⟶ V) (hd : IsChartCotangentDifferential hS a c V d)
    {R : Type} [CommRing R] (e : R ≃+* Γ(c.U, ⊤)) :
    letI := Module.compHom Γ(V, ⊤) e.toRingHom
    Module.Projective R Γ(V, ⊤) := by
  have hv := isFiniteLocallyFree_of_isChartCotangentDifferential hS a c V d hd
  exact (e.projective_restrictScalars_iff (ModuleCat.of Γ(c.U, ⊤) Γ(V, ⊤))).mpr
    (((Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen V).mp hv ⊤
      (isAffineOpen_top c.U)).2)

end HodgeAtoms.Stack
