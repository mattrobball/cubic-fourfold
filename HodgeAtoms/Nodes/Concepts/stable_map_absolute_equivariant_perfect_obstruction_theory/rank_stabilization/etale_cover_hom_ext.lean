module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_amplitude
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_open_cover.open_cover_detects_isIso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

/-- An étale representable map of stacks is flat and representable. -/
theorem isRepresentableWith_flat_of_etale {X : StackInGroupoids.{0}} {W : Scheme.{0}}
    (a : StackInGroupoids.Hom (schemeStack W) X)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a) :
    IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) a := by
  refine ⟨ha.1, ha.2.1, fun T t => ?_⟩
  obtain ⟨R, π, h⟩ := ha.2.2 T t
  have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := h
  exact ⟨R, π, inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
/-- Two maps of sheaves of modules on a Deligne-Mumford stack agree when they agree after pullback
to every member of an open cover of an étale atlas. -/
theorem modulePullback_hom_ext_of_etale_cover {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {W : Scheme.{0}} (a : StackInGroupoids.Hom (schemeStack W) X)
    (haE : IsRepresentableWith (HoldsViaSome @Etale) a)
    (haS : IsRepresentableWith (HoldsViaSome @Surjective) a)
    {I : Type} (V : I → W.Opens) (hV : ∀ w : W, ∃ i, w ∈ V i)
    {M N : DifferentialStackModules X} (f g : M ⟶ N)
    (h : ∀ i, (dmModulePullback ((schemeStackMap (V i).ι).vcomp a) hX
          (schemeStack_isDeligneMumford (V i).toScheme)).map f =
        (dmModulePullback ((schemeStackMap (V i).ι).vcomp a) hX
          (schemeStack_isDeligneMumford (V i).toScheme)).map g) : f = g := by
  have hW : IsDeligneMumford (schemeStack W) := schemeStack_isDeligneMumford W
  have hV' : ∀ i, IsDeligneMumford (schemeStack (V i).toScheme) :=
    fun i => schemeStack_isDeligneMumford _
  let A := dmModulePullback a hX hW
  let B := fun i : I => dmModulePullback (schemeStackMap (V i).ι) hW (hV' i)
  have hA := representableFlat_modulePullback_exact a hX hW (isRepresentableWith_flat_of_etale a haE)
  have hA' : PreservesFiniteLimits A := by
    dsimp only [A]; rw [dmModulePullback_def]; exact hA.1
  have hB : ∀ i, PreservesFiniteLimits (B i) := fun i => by
    dsimp only [B]; rw [dmModulePullback_def]
    exact (representableFlat_modulePullback_exact (schemeStackMap (V i).ι) hW (hV' i)
      (isRepresentableWith_flat_of_etale _ (schemeStackMap_representableEtale (V i).ι))).1
  have hBr : JointlyReflectIsomorphisms B := by
    dsimp only [B]
    simp only [dmModulePullback_def]
    exact ⟨fun u hu => isIso_of_modulePullback_openCover hW V hV hV' u hu⟩
  have hjoint : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
      ∃ (_ : PUnit.{1}) (R : SpaceRep a t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x := by
    intro T t x
    obtain ⟨R, π, hs⟩ := haS.2.2 T t
    let r : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toBase)
    obtain ⟨u, hu⟩ := hs.surj x
    refine ⟨PUnit.unit, R, Points.map π.a (schemePoint π.U u), ?_⟩
    calc
      Points.map R.toBase (Points.map π.a (schemePoint π.U u))
          = Points.map (π.a ≫ R.toBase) (schemePoint π.U u) := (pointsMap_comp π.a R.toBase _).symm
      _ = Points.map (yoneda.map r) (schemePoint π.U u) := by rw [yoneda.map_preimage]
      _ = schemePoint T (r u) := schemePoint_map r u
      _ = schemePoint T x := by rw [hu]
  have hAr : JointlyReflectIsomorphisms (fun _ : PUnit.{1} => A) := by
    dsimp only [A]
    rw [dmModulePullback_def]
    exact jointEtaleCharts_jointlyReflectIsomorphisms
      (instLim := fun _ : PUnit.{1} => hA.1) (instColim := fun _ : PUnit.{1} => hA.2) hX
      (fun _ : PUnit.{1} => W) (fun _ => a) (fun _ => haE) hjoint (fun _ => hW)
  refine hAr.jointlyFaithful.map_injective fun _ => hBr.jointlyFaithful.map_injective fun i => ?_
  let e := dmModulePullbackComp (schemeStackMap (V i).ι) a (hV' i) hW hX
  have hf : (B i).map (A.map f) ≫ e.hom.app N = e.hom.app M ≫ _ := e.hom.naturality f
  have hg : (B i).map (A.map g) ≫ e.hom.app N = e.hom.app M ≫ _ := e.hom.naturality g
  apply (cancel_mono (e.hom.app N)).mp
  rw [hf, hg]
  exact congrArg (e.hom.app M ≫ ·) (h i)

end HodgeAtoms
