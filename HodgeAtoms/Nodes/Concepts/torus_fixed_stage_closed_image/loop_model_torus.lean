module

public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.TorusReparametrizations
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.loop_model_split
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.split_torus_connected_fibres
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.split_torus_power_isogeny
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.MultiplicativeType

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped MonObj Obj

universe u

namespace HodgeAtoms

/-- Base change of the source split torus of a reparametrization along `b : U ⟶ S` yields a smooth
affine commutative group scheme over `U` with geometrically connected fibres, whose points over any
`D : Over U` identify naturally and multiplicatively with the sections of `i.presheaf` over
`(Over.map b).obj D`, and all sections of `i.presheaf` commute. -/
theorem torusReparametrization_baseChange_loopSetup
    {S : Scheme.{u}} {T : Grp (Over S)} (i : TorusReparametrizations T)
    {U : Scheme.{u}} (b : U ⟶ S) :
    ∃ (H : Grp (Over U)) (_ : IsCommMonObj H.X)
      (_ : IsAffineHom H.X.hom) (_ : Smooth H.X.hom) (_ : GeometricallyConnected H.X.hom)
      (pts : ∀ D : Over U, (D ⟶ H.X) ≃* i.presheaf.obj (op ((Over.map b).obj D))),
      (∀ {D E : Over U} (f : E ⟶ D) (a : D ⟶ H.X),
        pts E (f ≫ a) = (i.presheaf.map ((Over.map b).map f).op).hom (pts D a)) ∧
      (∀ (W : Over S) (s t : i.presheaf.obj (op W)), s * t = t * s) := by
  obtain ⟨H, I, hfin, ⟨eH⟩, pts, pts_nat, hi_mul_comm⟩ :=
    torusReparametrization_baseChange_splitSetup i b
  have hH_split : IsSplitTorusOver H := IsSplitTorusOver.of_iso_splitTorusOver eH
  have hH_comm : IsCommMonObj H.X := hH_split.isCommMonObj
  have hH_geom : GeometricallyConnected H.X.hom :=
    isSplitTorusOver_geometricallyConnected hH_split
  have hH_aff : IsAffineHom H.X.hom := by
    let eL : H.X.left ≅ (splitTorusOver U I).X.left :=
      (Grp.forget (Over U) ⋙ Over.forget U).mapIso eH
    have hw : eL.hom ≫ (splitTorusOver U I).X.hom = H.X.hom := Over.w eH.hom.hom.hom
    rw [← hw]
    infer_instance
  have hH_smooth : Smooth H.X.hom := by
    have hsplit : TauCeti.GroupScheme.IsSplitTorus (splitTorusOver U I) := by
      rw [splitTorusOver_def]
      have : AddGroup.FG (I →₀ ℤ) := AddGroup.fg_iff_mul_fg.mpr inferInstance
      exact TauCeti.GroupScheme.isSplitTorus_diagonalizable (S := U) (I →₀ ℤ)
    exact TauCeti.GroupScheme.IsSplitTorus.smooth (hsplit.of_iso eH.symm)
  exact ⟨H, hH_comm, hH_aff, hH_smooth, hH_geom, pts, pts_nat, hi_mul_comm⟩

end HodgeAtoms
