module

public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.TorusReparametrizations
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.split_torus_power_isogeny
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped MonObj Obj

universe u

namespace HodgeAtoms

/-- Base change of the source split torus of a reparametrization along `b : U ⟶ S` yields a group
scheme isomorphic to a split torus over `U`, whose points over any `D : Over U` identify naturally
and multiplicatively with the sections of `i.presheaf` over `(Over.map b).obj D`, and all sections
of `i.presheaf` commute. -/
theorem torusReparametrization_baseChange_splitSetup
    {S : Scheme.{u}} {T : Grp (Over S)} (i : TorusReparametrizations T)
    {U : Scheme.{u}} (b : U ⟶ S) :
    ∃ (H : Grp (Over U)) (I : Type u) (_ : Finite I) (_ : Nonempty (H ≅ splitTorusOver U I))
      (pts : ∀ D : Over U, (D ⟶ H.X) ≃* i.presheaf.obj (op ((Over.map b).obj D))),
      (∀ {D E : Over U} (f : E ⟶ D) (a : D ⟶ H.X),
        pts E (f ≫ a) = (i.presheaf.map ((Over.map b).map f).op).hom (pts D a)) ∧
      (∀ (W : Over S) (s t : i.presheaf.obj (op W)), s * t = t * s) := by
  let H : Grp (Over U) := (Over.pullback b).mapGrp.obj i.source
  obtain ⟨I, hfin, ⟨ei⟩⟩ := i.source_isSplitTorusOver
  have : Finite I := hfin
  let eH : H ≅ splitTorusOver U I :=
    (Over.pullback b).mapGrp.mapIso ei ≪≫
    eqToIso (congrArg (Over.pullback b).mapGrp.obj (splitTorusOver_def S I)) ≪≫
    (Over.mapGrpPullbackCompOfEq b
      (specULiftZIsTerminal.hom_ext (b ≫ specULiftZIsTerminal.from S)
        (specULiftZIsTerminal.from U))).app
      (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) I) ≪≫
    eqToIso (splitTorusOver_def U I).symm
  have hi_comm : IsCommMonObj i.source.X := i.source_isSplitTorusOver.isCommMonObj
  have hi_mul_comm : ∀ (W : Over S) (s t : i.presheaf.obj (op W)), s * t = t * s := by
    intro W s t
    have hmul := ((isCommMonObj_iff_isMulCommutative i.source.X).mp hi_comm W).is_comm.comm
    have hinj : Function.Injective (i.presheafIso.hom.app (op W)).hom := by
      intro x₁ x₂ hx
      have h1 := congrArg (fun k => (i.presheafIso.inv.app (op W)).hom k) hx
      have hid : ∀ z, (i.presheafIso.inv.app (op W)).hom ((i.presheafIso.hom.app (op W)).hom z) = z := by
        intro z
        exact congrArg (fun f : i.presheaf.obj (op W) ⟶ i.presheaf.obj (op W) => f.hom z)
          (i.presheafIso.hom_inv_id_app (op W))
      exact (hid x₁).symm.trans (h1.trans (hid x₂))
    apply hinj
    rw [map_mul, map_mul]
    exact hmul _ _
  let adjPts (D : Over U) : (D ⟶ H.X) ≃* ((Over.map b).obj D ⟶ i.source.X) :=
    { toFun := ((Over.mapPullbackAdj b).homEquiv D i.source.X).symm
      invFun := (Over.mapPullbackAdj b).homEquiv D i.source.X
      left_inv := ((Over.mapPullbackAdj b).homEquiv D i.source.X).apply_symm_apply
      right_inv := ((Over.mapPullbackAdj b).homEquiv D i.source.X).symm_apply_apply
      map_mul' := fun a c => by
        let a' : D ⟶ (Over.pullback b).obj i.source.X := a
        let c' : D ⟶ (Over.pullback b).obj i.source.X := c
        have h : ((Over.mapPullbackAdj b).homEquiv D
            (MonoidalCategory.tensorObj i.source.X i.source.X)).symm
            (CartesianMonoidalCategory.lift a' c' ≫
              Functor.LaxMonoidal.μ (Over.pullback b) i.source.X i.source.X) =
            CartesianMonoidalCategory.lift
              (((Over.mapPullbackAdj b).homEquiv D i.source.X).symm a')
              (((Over.mapPullbackAdj b).homEquiv D i.source.X).symm c') := by
          ext1
          · rw [CartesianMonoidalCategory.lift_fst, ← Adjunction.homEquiv_naturality_right_symm,
              Category.assoc, Functor.Monoidal.μ_fst, CartesianMonoidalCategory.lift_fst]
          · rw [CartesianMonoidalCategory.lift_snd, ← Adjunction.homEquiv_naturality_right_symm,
              Category.assoc, Functor.Monoidal.μ_snd, CartesianMonoidalCategory.lift_snd]
        rw [Hom.mul_def, Hom.mul_def]
        change ((Over.mapPullbackAdj b).homEquiv D i.source.X).symm
            (CartesianMonoidalCategory.lift a' c' ≫
              Functor.LaxMonoidal.μ (Over.pullback b) i.source.X i.source.X ≫
              (Over.pullback b).map μ[i.source.X]) = _
        rw [← Category.assoc, Adjunction.homEquiv_naturality_right_symm]
        exact congrArg (· ≫ μ[i.source.X]) h }
  let toYon (W : Over S) : (W ⟶ i.source.X) ≃* (yonedaGrp.obj i.source).obj (op W) :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  let isoEquiv (W : Over S) : (yonedaGrp.obj i.source).obj (op W) ≃* i.presheaf.obj (op W) :=
    { toFun := fun g => (i.presheafIso.inv.app (op W)).hom g
      invFun := fun s => (i.presheafIso.hom.app (op W)).hom s
      left_inv := fun g =>
        congrArg (fun f : (yonedaGrp.obj i.source).obj (op W) ⟶ _ => f.hom g)
          (i.presheafIso.inv_hom_id_app (op W))
      right_inv := fun s =>
        congrArg (fun f : i.presheaf.obj (op W) ⟶ _ => f.hom s)
          (i.presheafIso.hom_inv_id_app (op W))
      map_mul' := fun g₁ g₂ => map_mul (i.presheafIso.inv.app (op W)).hom g₁ g₂ }
  let pts (D : Over U) : (D ⟶ H.X) ≃* i.presheaf.obj (op ((Over.map b).obj D)) :=
    (adjPts D).trans ((toYon ((Over.map b).obj D)).trans (isoEquiv ((Over.map b).obj D)))
  have pts_nat : ∀ {D E : Over U} (f : E ⟶ D) (a : D ⟶ H.X),
      pts E (f ≫ a) = (i.presheaf.map ((Over.map b).map f).op).hom (pts D a) := by
    intro D E f a
    have hadj : adjPts E (f ≫ a) = (Over.map b).map f ≫ adjPts D a :=
      Adjunction.homEquiv_naturality_left_symm _ _ _
    have hyon : toYon ((Over.map b).obj E) (adjPts E (f ≫ a)) =
        ((yonedaGrp.obj i.source).map ((Over.map b).map f).op).hom
          (toYon ((Over.map b).obj D) (adjPts D a)) := hadj
    change (i.presheafIso.inv.app (op ((Over.map b).obj E))).hom
        (toYon ((Over.map b).obj E) (adjPts E (f ≫ a))) =
      (i.presheaf.map ((Over.map b).map f).op).hom
        ((i.presheafIso.inv.app (op ((Over.map b).obj D))).hom
          (toYon ((Over.map b).obj D) (adjPts D a)))
    rw [hyon]
    exact congrArg (fun φ : (yonedaGrp.obj i.source).obj (op ((Over.map b).obj D)) ⟶
        i.presheaf.obj (op ((Over.map b).obj E)) =>
      φ.hom (toYon ((Over.map b).obj D) (adjPts D a)))
      (i.presheafIso.inv.naturality ((Over.map b).map f).op)
  exact ⟨H, I, hfin, ⟨eH⟩, pts, pts_nat, hi_mul_comm⟩

end HodgeAtoms
