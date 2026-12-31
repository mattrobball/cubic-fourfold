module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.SpaceRepGroupoidMatch
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_naturality_hom_app
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The morphism on arrow schemes induced between the relation groupoids of a presentation
and of its 2-cartesian pullback (Stacks Project, Tags 0DUQ and 0DU9), constructed from the
actual representation point `R`, the comparison `e`, and the modification `μ` of the
2-cartesian square: the pointwise transport isomorphisms `αobj` and `ψobj` are the local
definitions in the statement, `ψ` commutes with source, target, unit, inverse and
composition, and the pointwise formula `hψpt` holds. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_groupoid_hom_arrow_pullback_package_psi_construction"]
theorem wellNighAffine_coarseInduced_etale_groupoidHom_arrowPullbackPackage_psiConstruction
    (W' W : StackInGroupoids.{u}) (V P : Scheme.{u})
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (vP : StackInGroupoids.Hom (schemeStack P) W')
    (g : StackInGroupoids.Hom W' W) (gP : P ⟶ V)
    (R : SpaceRep g v) (e : yoneda.obj P ≅ R.space)
    (heP : e.hom ≫ R.toBase = yoneda.map gP)
    (μ : Pseudofunctor.StrongTrans.Modification
      ((ofPresheafHom e.hom).vcomp
        (R.bicategoricalEquivalence.hom.vcomp
          (TauCeti.Stack.twoFiberProduct.fst g v))) vP)
    (S SP : Scheme.{u})
    (Rrep : SpaceRep v v) (ε : yoneda.obj S ≅ Rrep.space) (GA : AffineSchemeGroupoid V S)
    (hsS : ε.hom ≫ Rrep.toSource = yoneda.map GA.source)
    (htS : ε.hom ≫ Rrep.toBase = yoneda.map GA.target)
    (hmatchS : SpaceRepGroupoidMatch Rrep ε GA)
    (RrepP : SpaceRep vP vP) (εP : yoneda.obj SP ≅ RrepP.space)
    (GP : AffineSchemeGroupoid P SP)
    (hsP : εP.hom ≫ RrepP.toSource = yoneda.map GP.source)
    (htP : εP.hom ≫ RrepP.toBase = yoneda.map GP.target)
    (hmatchP : SpaceRepGroupoidMatch RrepP εP GP) :
    let αobj : ∀ {T : Scheme.{u}} (a : (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩),
        (g.app ⟨op T⟩).toFunctor.obj ((vP.app ⟨op T⟩).toFunctor.obj a) ≅
          (v.app ⟨op T⟩).toFunctor.obj
            (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
              ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) :=
      fun {T} a => by
        have ha : ((ofPresheafHom e.hom).app ⟨op T⟩).toFunctor.obj a =
            (show ULift.{u + 1} (Discrete (R.space.obj (op T))) from
              ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩) := by
          apply (Pseudofunctor.ofPresheaf.objEquiv (op T)).injective
          exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj e.hom a
        have hμcomp_dom : (((ofPresheafHom e.hom).vcomp
              (R.bicategoricalEquivalence.hom.vcomp
                (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v))).app ⟨op T⟩).toFunctor.obj a =
            (R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).fst := by
          show ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v).app ⟨op T⟩).toFunctor.obj
              ((R.bicategoricalEquivalence.hom.app ⟨op T⟩).toFunctor.obj
                (((ofPresheafHom e.hom).app ⟨op T⟩).toFunctor.obj a)) = _
          rw [ha, R.bicategoricalEquivalence_hom_app_obj, ← R.objOf_eq]
          rfl
        have hR_snd_eq : (R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).snd =
            (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
              ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) := by
          apply pt_injective
          have h1 : R.toBase.app (op T) (e.hom.app (op T) (pt (yoneda.obj P) a)) =
              pt (yoneda.obj P) a ≫ gP := by
            have h := congrArg (fun α : yoneda.obj P ⟶ yoneda.obj V =>
              α.app (op T) (pt (yoneda.obj P) a)) heP
            simpa using h
          rw [R.toBase_app] at h1
          exact h1.trans ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj V)
            (op T)).apply_symm_apply _).symm
        haveI := W'.isGroupoid T
        haveI : IsIso ((μ.app ⟨op T⟩).toNatTrans.app a) :=
          CategoryTheory.IsGroupoid.all_isIso _
        exact ((g.app ⟨op T⟩).toFunctor.mapIso (asIso ((μ.app ⟨op T⟩).toNatTrans.app a))).symm ≪≫
          eqToIso (congrArg (g.app ⟨op T⟩).toFunctor.obj hμcomp_dom) ≪≫
          (R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).iso ≪≫
          eqToIso (congrArg (v.app ⟨op T⟩).toFunctor.obj hR_snd_eq)
    let ψobj : ∀ {T : Scheme.{u}}
        (c : Limits.CategoricalPullback (vP.app ⟨op T⟩).toFunctor (vP.app ⟨op T⟩).toFunctor),
        Limits.CategoricalPullback (v.app ⟨op T⟩).toFunctor (v.app ⟨op T⟩).toFunctor :=
      fun {T} c => ⟨(show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
          ⟨⟨pt (yoneda.obj P) c.fst ≫ gP⟩⟩),
        (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
          ⟨⟨pt (yoneda.obj P) c.snd ≫ gP⟩⟩),
        (αobj c.fst).symm ≪≫ (g.app ⟨op T⟩).toFunctor.mapIso c.iso ≪≫ αobj c.snd⟩
    ∃ ψ : SP ⟶ S,
      ψ ≫ GA.source = GP.source ≫ gP ∧
      ψ ≫ GA.target = GP.target ≫ gP ∧
      GP.unit ≫ ψ = gP ≫ GA.unit ∧
      (∀ {T : Scheme.{u}} (r : T ⟶ SP), r ≫ GP.inverse ≫ ψ = r ≫ ψ ≫ GA.inverse) ∧
      (∀ {T : Scheme.{u}} (p q : T ⟶ SP) (h : p ≫ GP.target = q ≫ GP.source)
        (h' : p ≫ ψ ≫ GA.target = q ≫ ψ ≫ GA.source),
        (CategoryTheory.Limits.pullback.lift p q h ≫ GP.composition) ≫ ψ =
          CategoryTheory.Limits.pullback.lift (p ≫ ψ) (q ≫ ψ) h' ≫ GA.composition) ∧
      (∀ {T : Scheme.{u}} (r : T ⟶ SP),
        ε.hom.app (op T) (r ≫ ψ) =
          Rrep.pointOf (ψobj (RrepP.objOf (εP.hom.app (op T) r)))) := by
  classical
  have hsub : ∀ {U : Scheme.{u}} {T : Scheme.{u}}
      {x y : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩} (f g : x ⟶ y), f = g := by
    intro U T x y f g
    have h : ∀ a c : (x.down ⟶ y.down), a = c := fun a c => by cases a; cases c; rfl
    exact h f g
  have hpt_mk : ∀ {U T : Scheme.{u}} (m : T ⟶ U),
      pt (yoneda.obj U) (show (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨m⟩⟩) = m :=
    fun m => (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj _)
      (op _)).apply_symm_apply m
  have hpt_restr : ∀ {U X T : Scheme.{u}} (f : X ⟶ T)
      (a : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩),
      pt (yoneda.obj U) (((schemeStack U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a) =
        f ≫ pt (yoneda.obj U) a := by
    intro U X T f a
    exact Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj U) f.op.toLoc a
  have hobjV : ∀ {X T : Scheme.{u}} (f : X ⟶ T) (m : T ⟶ V),
      ((schemeStack V).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨m⟩⟩) =
        (show (schemeStack V).toSchPseudofunctor.obj ⟨op X⟩ from ⟨⟨f ≫ m⟩⟩) := by
    intro X T f m
    apply pt_injective
    rw [hpt_mk]
    exact hpt_restr f _
  have hε_hom_inv : ∀ {T : Scheme.{u}} (x : Rrep.space.obj (op T)),
      ε.hom.app (op T) (ε.inv.app (op T) x) = x := by
    intro T x
    have key := ConcreteCategory.congr_hom (congrArg
      (fun α : Rrep.space ⟶ Rrep.space => α.app (op T)) ε.inv_hom_id) x
    simpa [NatTrans.comp_app, ConcreteCategory.comp_apply] using key
  have hε_inv_hom : ∀ {T : Scheme.{u}} (x : (yoneda.obj S).obj (op T)),
      ε.inv.app (op T) (ε.hom.app (op T) x) = x := by
    intro T x
    have key := ConcreteCategory.congr_hom (congrArg
      (fun α : yoneda.obj S ⟶ yoneda.obj S => α.app (op T)) ε.hom_inv_id) x
    simpa [NatTrans.comp_app, ConcreteCategory.comp_apply] using key
  have hεP_hom_inv : ∀ {T : Scheme.{u}} (x : RrepP.space.obj (op T)),
      εP.hom.app (op T) (εP.inv.app (op T) x) = x := by
    intro T x
    have key := ConcreteCategory.congr_hom (congrArg
      (fun α : RrepP.space ⟶ RrepP.space => α.app (op T)) εP.inv_hom_id) x
    simpa [NatTrans.comp_app, ConcreteCategory.comp_apply] using key
  have hεP_inv_hom : ∀ {T : Scheme.{u}} (x : (yoneda.obj SP).obj (op T)),
      εP.inv.app (op T) (εP.hom.app (op T) x) = x := by
    intro T x
    have key := ConcreteCategory.congr_hom (congrArg
      (fun α : yoneda.obj SP ⟶ yoneda.obj SP => α.app (op T)) εP.hom_inv_id) x
    simpa [NatTrans.comp_app, ConcreteCategory.comp_apply] using key
  have he_hom_inv : ∀ {T : Scheme.{u}} (x : R.space.obj (op T)),
      e.hom.app (op T) (e.inv.app (op T) x) = x := by
    intro T x
    have key := ConcreteCategory.congr_hom (congrArg
      (fun α : R.space ⟶ R.space => α.app (op T)) e.inv_hom_id) x
    simpa [NatTrans.comp_app, ConcreteCategory.comp_apply] using key
  have he_inv_hom : ∀ {T : Scheme.{u}} (x : (yoneda.obj P).obj (op T)),
      e.inv.app (op T) (e.hom.app (op T) x) = x := by
    intro T x
    have key := ConcreteCategory.congr_hom (congrArg
      (fun α : yoneda.obj P ⟶ yoneda.obj P => α.app (op T)) e.hom_inv_id) x
    simpa [NatTrans.comp_app, ConcreteCategory.comp_apply] using key
  have hinjS : ∀ {T : Scheme.{u}} {x y : T ⟶ S},
      ε.hom.app (op T) x = ε.hom.app (op T) y → x = y := by
    intro T x y h
    have h2 := congrArg (ε.inv.app (op T)) h
    rwa [hε_inv_hom, hε_inv_hom] at h2
  have hinjP : ∀ {T : Scheme.{u}} {x y : T ⟶ SP},
      εP.hom.app (op T) x = εP.hom.app (op T) y → x = y := by
    intro T x y h
    have h2 := congrArg (εP.inv.app (op T)) h
    rwa [hεP_inv_hom, hεP_inv_hom] at h2
  have hpt_fstS : ∀ {T : Scheme.{u}} (r : T ⟶ S),
      pt (yoneda.obj V) (Rrep.objOf (ε.hom.app (op T) r)).fst = r ≫ GA.source := by
    intro T r
    have h1 : pt (yoneda.obj V) (Rrep.objOf (ε.hom.app (op T) r)).fst = r ≫ GA.source := by
      change (ε.hom ≫ Rrep.toSource).app (op T) r = r ≫ GA.source
      rw [hsS]
      rfl
    exact h1
  have hpt_sndS : ∀ {T : Scheme.{u}} (r : T ⟶ S),
      pt (yoneda.obj V) (Rrep.objOf (ε.hom.app (op T) r)).snd = r ≫ GA.target := by
    intro T r
    have h1 : pt (yoneda.obj V) (Rrep.objOf (ε.hom.app (op T) r)).snd = r ≫ GA.target := by
      change (ε.hom ≫ Rrep.toBase).app (op T) r = r ≫ GA.target
      rw [htS]
      rfl
    exact h1
  have hpt_fstP : ∀ {T : Scheme.{u}} (r : T ⟶ SP),
      pt (yoneda.obj P) (RrepP.objOf (εP.hom.app (op T) r)).fst = r ≫ GP.source := by
    intro T r
    have h1 : pt (yoneda.obj P) (RrepP.objOf (εP.hom.app (op T) r)).fst = r ≫ GP.source := by
      change (εP.hom ≫ RrepP.toSource).app (op T) r = r ≫ GP.source
      rw [hsP]
      rfl
    exact h1
  have hpt_sndP : ∀ {T : Scheme.{u}} (r : T ⟶ SP),
      pt (yoneda.obj P) (RrepP.objOf (εP.hom.app (op T) r)).snd = r ≫ GP.target := by
    intro T r
    have h1 : pt (yoneda.obj P) (RrepP.objOf (εP.hom.app (op T) r)).snd = r ≫ GP.target := by
      change (εP.hom ≫ RrepP.toBase).app (op T) r = r ≫ GP.target
      rw [htP]
      rfl
    exact h1
  have htoSource_pointOfS : ∀ {T : Scheme.{u}}
      (c : Limits.CategoricalPullback (v.app ⟨op T⟩).toFunctor (v.app ⟨op T⟩).toFunctor),
      Rrep.toSource.app (op T) (Rrep.pointOf c) = pt (yoneda.obj V) c.fst := by
    intro T c
    rw [Rrep.toSource_app]
    obtain ⟨e1⟩ := Rrep.pointOf_eq_iff.mp (Rrep.pointOf_objOf (Rrep.pointOf c))
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V) e1.hom.fst
  have htoBase_pointOfS : ∀ {T : Scheme.{u}}
      (c : Limits.CategoricalPullback (v.app ⟨op T⟩).toFunctor (v.app ⟨op T⟩).toFunctor),
      Rrep.toBase.app (op T) (Rrep.pointOf c) = pt (yoneda.obj V) c.snd := by
    intro T c
    rw [Rrep.toBase_app]
    obtain ⟨e1⟩ := Rrep.pointOf_eq_iff.mp (Rrep.pointOf_objOf (Rrep.pointOf c))
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V) e1.hom.snd
  have htoBase_pointOfR : ∀ {T : Scheme.{u}}
      (c : Limits.CategoricalPullback (g.app ⟨op T⟩).toFunctor (v.app ⟨op T⟩).toFunctor),
      R.toBase.app (op T) (R.pointOf c) = pt (yoneda.obj V) c.snd := by
    intro T c
    rw [R.toBase_app]
    obtain ⟨e1⟩ := R.pointOf_eq_iff.mp (R.pointOf_objOf (R.pointOf c))
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V) e1.hom.snd
  have hR_snd_pt : ∀ {T : Scheme.{u}} (m : T ⟶ P),
      pt (yoneda.obj V) (R.objOf (e.hom.app (op T) m)).snd = m ≫ gP := by
    intro T m
    have h1 : R.toBase.app (op T) (e.hom.app (op T) m) = m ≫ gP := by
      have h := congrArg (fun α : yoneda.obj P ⟶ yoneda.obj V => α.app (op T) m) heP
      simpa using h
    rw [R.toBase_app] at h1
    exact h1
  have hR_snd_eq : ∀ {T : Scheme.{u}} (m : T ⟶ P),
      (R.objOf (e.hom.app (op T) m)).snd =
        (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨m ≫ gP⟩⟩) := by
    intro T m
    apply pt_injective
    rw [hR_snd_pt, hpt_mk]
  have hμcomp_dom : ∀ {T : Scheme.{u}}
      (a : (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩),
      (((ofPresheafHom e.hom).vcomp (R.bicategoricalEquivalence.hom.vcomp
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v))).app ⟨op T⟩).toFunctor.obj a =
        (R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).fst := by
    intro T a
    have ha : ((ofPresheafHom e.hom).app ⟨op T⟩).toFunctor.obj a =
        (show ULift.{u + 1} (Discrete (R.space.obj (op T))) from
          ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (op T)).injective
      exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj e.hom a
    show ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v).app ⟨op T⟩).toFunctor.obj
        ((R.bicategoricalEquivalence.hom.app ⟨op T⟩).toFunctor.obj
          (((ofPresheafHom e.hom).app ⟨op T⟩).toFunctor.obj a)) = _
    rw [ha, R.bicategoricalEquivalence_hom_app_obj, ← R.objOf_eq]
    rfl
  let αobj : ∀ {T : Scheme.{u}} (a : (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩),
      (g.app ⟨op T⟩).toFunctor.obj ((vP.app ⟨op T⟩).toFunctor.obj a) ≅
        (v.app ⟨op T⟩).toFunctor.obj
          (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
            ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) :=
    fun {T} a => by
      haveI := W'.isGroupoid T
      haveI : IsIso ((μ.app ⟨op T⟩).toNatTrans.app a) :=
        CategoryTheory.IsGroupoid.all_isIso _
      exact ((g.app ⟨op T⟩).toFunctor.mapIso (asIso ((μ.app ⟨op T⟩).toNatTrans.app a))).symm ≪≫
        eqToIso (congrArg (g.app ⟨op T⟩).toFunctor.obj (hμcomp_dom a)) ≪≫
        (R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).iso ≪≫
        eqToIso (congrArg (v.app ⟨op T⟩).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) a)))
  have hαeq : ∀ {T : Scheme.{u}} (a : (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩),
      (g.app ⟨op T⟩).toFunctor.map ((μ.app ⟨op T⟩).toNatTrans.app a) ≫ (αobj a).hom =
        eqToHom (congrArg (g.app ⟨op T⟩).toFunctor.obj (hμcomp_dom a)) ≫
          (R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).iso.hom ≫
          eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) a))) := by
    intro T a
    show (g.app ⟨op T⟩).toFunctor.map ((μ.app ⟨op T⟩).toNatTrans.app a) ≫
        (((g.app ⟨op T⟩).toFunctor.mapIso (asIso ((μ.app ⟨op T⟩).toNatTrans.app a))).symm ≪≫
          eqToIso (congrArg (g.app ⟨op T⟩).toFunctor.obj (hμcomp_dom a)) ≪≫
          (R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).iso ≪≫
          eqToIso (congrArg (v.app ⟨op T⟩).toFunctor.obj
            (hR_snd_eq (pt (yoneda.obj P) a)))).hom = _
    simp [Category.assoc]
  have hαeq' : ∀ {T : Scheme.{u}} (a : (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩),
      (g.app ⟨op T⟩).toFunctor.map ((μ.app ⟨op T⟩).toNatTrans.app a) ≫ (αobj a).hom =
        (R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).iso.hom ≫
          eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) a))) := by
    intro T a
    rw [hαeq]
    have h1 : eqToHom (congrArg (g.app ⟨op T⟩).toFunctor.obj (hμcomp_dom a)) = 𝟙 _ := rfl
    rw [h1]
    exact Category.id_comp _
  have hsub' : ∀ {F : Scheme.{u}ᵒᵖ ⥤ Type u} {T : Scheme.{u}}
      {x y : (Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨op T⟩} (f g : x ⟶ y), f = g := by
    intro F T x y f g
    have h : ∀ a c : (x.down ⟶ y.down), a = c := fun a c => by cases a; cases c; rfl
    exact h f g
  have hmapEqToHom : ∀ {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D]
      (F : C ⥤ D) {x y : C} (p : x = y), F.map (eqToHom p) = eqToHom (congrArg F.obj p) := by
    intro C _ D _ F x y p
    cases p
    simp
  have heqIsoHom : ∀ {C : Type (u + 1)} [Category.{u} C] {x y : C} (h : x = y),
      (eqToIso h).hom = eqToHom h := by
    intro C _ x y h
    cases h
    rfl
  have hα_congr : ∀ {T : Scheme.{u}}
      {a b : (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩} (h : a = b),
      (g.app ⟨op T⟩).toFunctor.map
          (eqToHom (congrArg (vP.app ⟨op T⟩).toFunctor.obj h)) ≫ (αobj b).hom =
        (αobj a).hom ≫ eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
          (congrArg (fun x => (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
            ⟨⟨pt (yoneda.obj P) x ≫ gP⟩⟩)) h)) := by
    intro T a b h
    cases h
    simp
  have hobj_a : ∀ {X T : Scheme.{u}} (f : X ⟶ T)
      (a : (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩),
      ((schemeStack V).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
            ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) =
        (show (schemeStack V).toSchPseudofunctor.obj ⟨op X⟩ from
          ⟨⟨pt (yoneda.obj P) (((schemeStack P).toSchPseudofunctor.map
            f.op.toLoc).toFunctor.obj a) ≫ gP⟩⟩) := by
    intro X T f a
    rw [hobjV]
    congr 1
  have hαnat : ∀ {X T : Scheme.{u}} (f : X ⟶ T)
      (a : (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩),
      (αobj (((schemeStack P).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a)).hom =
        (g.app ⟨op X⟩).toFunctor.map ((vP.naturality f.op.toLoc).hom.toNatTrans.app a) ≫
        (g.naturality f.op.toLoc).hom.toNatTrans.app ((vP.app ⟨op T⟩).toFunctor.obj a) ≫
        (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (αobj a).hom ≫
        (v.naturality f.op.toLoc).inv.toNatTrans.app
          (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
            ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫
        (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a)) := by
    intro X T f a
    haveI := W'.isGroupoid X
    haveI : IsIso ((μ.app ⟨op X⟩).toNatTrans.app
        (((schemeStack P).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a)) :=
      CategoryTheory.IsGroupoid.all_isIso _
    have hpt_eq : e.hom.app (op X)
          (pt (yoneda.obj P) (((schemeStack P).toSchPseudofunctor.map
            f.op.toLoc).toFunctor.obj a)) =
        R.space.map f.op (e.hom.app (op T) (pt (yoneda.obj P) a)) := by
      rw [hpt_restr]
      exact NatTrans.naturality_apply e.hom f.op (pt (yoneda.obj P) a)
    have hXfst : (R.objOf (e.hom.app (op X)
          (pt (yoneda.obj P) (((schemeStack P).toSchPseudofunctor.map
            f.op.toLoc).toFunctor.obj a)))).fst =
        (R.objOf (R.space.map f.op (e.hom.app (op T) (pt (yoneda.obj P) a)))).fst :=
      congrArg (fun z => (R.objOf z).fst) hpt_eq
    have hdd : R.objOf (e.hom.app (op X)
          (pt (yoneda.obj P) (((schemeStack P).toSchPseudofunctor.map
            f.op.toLoc).toFunctor.obj a))) =
        R.objOf (R.space.map f.op (e.hom.app (op T) (pt (yoneda.obj P) a))) :=
      congrArg R.objOf hpt_eq
    have hEqM : (μ.app ⟨op X⟩).toNatTrans.app
          (((schemeStack P).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a) ≫
          (vP.naturality f.op.toLoc).hom.toNatTrans.app a =
        (((ofPresheafHom e.hom).vcomp (R.bicategoricalEquivalence.hom.vcomp
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v))).naturality
            f.op.toLoc).hom.toNatTrans.app a ≫
          (W'.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            ((μ.app ⟨op T⟩).toNatTrans.app a) := by
      have h := congrArg (fun τ => τ.toNatTrans.app a) (μ.naturality f.op.toLoc)
      exact h
    have hvcomp : ∀ {F G H : SchPseudofunctor.{u}} (η : F ⟶ G) (θ : G ⟶ H)
        {X' Y' : Scheme.{u}ᵒᵖ} (u' : X' ⟶ Y') (x : F.obj ⟨X'⟩),
        ((η.vcomp θ).naturality u'.toLoc).hom.toNatTrans.app x =
          (θ.app ⟨Y'⟩).toFunctor.map ((η.naturality u'.toLoc).hom.toNatTrans.app x) ≫
            (θ.naturality u'.toLoc).hom.toNatTrans.app ((η.app ⟨X'⟩).toFunctor.obj x) := by
      intro F G H η θ X' Y' u' x
      change (𝟙 _ ≫ (θ.app ⟨Y'⟩).toFunctor.map ((η.naturality u'.toLoc).hom.toNatTrans.app x) ≫
          𝟙 _ ≫ (θ.naturality u'.toLoc).hom.toNatTrans.app
            ((η.app ⟨X'⟩).toFunctor.obj x) ≫ 𝟙 _) = _
      simp only [Category.id_comp, Category.comp_id]
    have hEqC0 : (((ofPresheafHom e.hom).vcomp (R.bicategoricalEquivalence.hom.vcomp
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v))).naturality
            f.op.toLoc).hom.toNatTrans.app a =
        eqToHom hXfst ≫
          ((R.naturality f.op).hom.app (show ULift.{u + 1} (Discrete (R.space.obj (op T)))
            from ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩)).fst := by
      have hobj_eq : ((ofPresheafHom e.hom).app ⟨op X⟩).toFunctor.obj
            (((schemeStack P).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a) =
          (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map
              f.op.toLoc).toFunctor.obj
            (((ofPresheafHom e.hom).app ⟨op T⟩).toFunctor.obj a)) := by
        apply (Pseudofunctor.ofPresheaf.objEquiv (op X)).injective
        have e1 := Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj e.hom
          (((schemeStack P).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a)
        have e2 := Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := R.space)
          f.op.toLoc (((ofPresheafHom e.hom).app ⟨op T⟩).toFunctor.obj a)
        have e3 := Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj e.hom a
        exact e1.trans (hpt_eq.trans ((congrArg (R.space.map f.op) e3.symm).trans e2.symm))
      have hxe : ((ofPresheafHom e.hom).app ⟨op T⟩).toFunctor.obj a =
          (show ULift.{u + 1} (Discrete (R.space.obj (op T))) from
            ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩) := by
        apply (Pseudofunctor.ofPresheaf.objEquiv (op T)).injective
        exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj e.hom a
      have hfstnat : ∀ (z : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g v).obj ⟨op T⟩),
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v).naturality
            f.op.toLoc).hom.toNatTrans.app z = 𝟙 _ := fun z => rfl
      have hmapθ : ((R.bicategoricalEquivalence.hom.vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v)).app
              ⟨op X⟩).toFunctor.map (eqToHom hobj_eq) =
          eqToHom hXfst := by
        have hmapEqθ : ∀ {x y : ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
            R.space).obj ⟨op X⟩)} (p : x = y),
            ((R.bicategoricalEquivalence.hom.vcomp
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v)).app
                ⟨op X⟩).toFunctor.map (eqToHom p) =
              eqToHom (congrArg ((R.bicategoricalEquivalence.hom.vcomp
                (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v)).app
                  ⟨op X⟩).toFunctor.obj p) := by
          intro x y p
          cases p
          show ((R.bicategoricalEquivalence.hom.vcomp
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v)).app
                ⟨op X⟩).toFunctor.map (𝟙 _) = 𝟙 _
          exact CategoryTheory.Functor.map_id _ _
        rw [hmapEqθ]
        congr 1
      have hbic : (R.bicategoricalEquivalence.hom.naturality f.op.toLoc).hom.toNatTrans.app
            (((ofPresheafHom e.hom).app ⟨op T⟩).toFunctor.obj a) =
          (R.naturality f.op).hom.app (show ULift.{u + 1} (Discrete (R.space.obj (op T)))
            from ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩) :=
        SpaceRep.bicategoricalEquivalence_hom_naturality_hom_app R f.op _
      have hfstmap : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v).app
            ⟨op X⟩).toFunctor.map
            ((R.naturality f.op).hom.app (show ULift.{u + 1} (Discrete (R.space.obj (op T)))
              from ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩)) =
          ((R.naturality f.op).hom.app (show ULift.{u + 1} (Discrete (R.space.obj (op T)))
            from ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩)).fst := rfl
      refine Eq.trans (hvcomp _ _ _ _) ?_
      show ((R.bicategoricalEquivalence.hom.vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v)).app
              ⟨op X⟩).toFunctor.map
            (((ofPresheafHom e.hom).naturality f.op.toLoc).hom.toNatTrans.app a) ≫
          (((R.bicategoricalEquivalence.hom.vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v)).naturality
              f.op.toLoc).hom.toNatTrans.app
            (((ofPresheafHom e.hom).app ⟨op T⟩).toFunctor.obj a)) =
        eqToHom hXfst ≫
          ((R.naturality f.op).hom.app (show ULift.{u + 1} (Discrete (R.space.obj (op T)))
            from ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩)).fst
      rw [hvcomp _ _ _ _, hbic, hfstnat]
      refine (congrArg (fun w => _ ≫ w) (Category.comp_id _)).trans ?_
      rw [hsub' (((ofPresheafHom e.hom).naturality f.op.toLoc).hom.toNatTrans.app a)
        (eqToHom hobj_eq)]
      congr 1
    have hgnatrestr : ∀ {Z : (W.toSchPseudofunctor.obj ⟨op X⟩)}
        (w' : (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            ((v.app ⟨op T⟩).toFunctor.obj
              ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).snd)) ⟶ Z),
        (g.naturality f.op.toLoc).hom.toNatTrans.app
            ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).fst) ≫
          (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).iso.hom) ≫ w' =
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g v f.op).obj
            (R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a)))).iso.hom) ≫
          (v.naturality f.op.toLoc).hom.toNatTrans.app
            ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).snd) ≫ w' := by
      intro Z w'
      have hbase : (g.naturality f.op.toLoc).hom.toNatTrans.app
            ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).fst) ≫
          (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).iso.hom) =
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g v f.op).obj
            (R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a)))).iso.hom) ≫
          (v.naturality f.op.toLoc).hom.toNatTrans.app
            ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).snd) := by
        have hmapiso := twoFibreProduct_map_obj_iso_hom.{u, u + 1} (f := g) (g := v) f.op
          (R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a)))
        have key : (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g v f.op).obj
              (R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a)))).iso.hom) ≫
            (v.naturality f.op.toLoc).hom.toNatTrans.app
              ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).snd) =
          (g.naturality f.op.toLoc).hom.toNatTrans.app
              ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).fst) ≫
            (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).iso.hom) := by
          exact (((congrArg (· ≫ _) hmapiso).trans (Category.assoc _ _ _)).trans
            ((congrArg _ (Category.assoc _ _ _)).trans
              ((congrArg _ (congrArg _ (Cat.Hom.inv_hom_id_toNatTrans_app _ _))).trans
                (congrArg _ (Category.comp_id _)))))
        exact key.symm
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ w') hbase)).trans
        (Category.assoc _ _ _)
    have hrw' : ∀ {Z : (W.toSchPseudofunctor.obj ⟨op X⟩)}
        (w' : (v.app ⟨op X⟩).toFunctor.obj
            (((schemeStack V).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).snd)) ⟶ Z),
        (g.app ⟨op X⟩).toFunctor.map
            (((R.naturality f.op).hom.app (show ULift.{u + 1} (Discrete (R.space.obj (op T)))
              from ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩)).fst) ≫
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g v f.op).obj
            (R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a)))).iso.hom) ≫ w' =
        ((R.objOf (R.space.map f.op (e.hom.app (op T) (pt (yoneda.obj P) a)))).iso.hom) ≫
          (v.app ⟨op X⟩).toFunctor.map
            (((R.naturality f.op).hom.app (show ULift.{u + 1} (Discrete (R.space.obj (op T)))
              from ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩)).snd) ≫ w' := by
      intro Z w'
      have hrw := ((R.naturality f.op).hom.app
        (show ULift.{u + 1} (Discrete (R.space.obj (op T))) from
          ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩)).w
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ w') hrw)).trans
        (Category.assoc _ _ _)
    have hnat_inv' : ∀ {Z : (W.toSchPseudofunctor.obj ⟨op X⟩)}
        (w' : (v.app ⟨op X⟩).toFunctor.obj
            (show (schemeStack V).toSchPseudofunctor.obj ⟨op X⟩ from
              ⟨⟨pt (yoneda.obj P) (((schemeStack P).toSchPseudofunctor.map
                f.op.toLoc).toFunctor.obj a) ≫ gP⟩⟩) ⟶ Z),
        (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) a)))) ≫
          (v.naturality f.op.toLoc).inv.toNatTrans.app
            (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
              ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫ w' =
        (v.naturality f.op.toLoc).inv.toNatTrans.app
            ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).snd) ≫
          (v.app ⟨op X⟩).toFunctor.map
            (eqToHom (congrArg ((schemeStack V).toSchPseudofunctor.map
              f.op.toLoc).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) a)))) ≫ w' := by
      intro Z w'
      have hbase : (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) a)))) ≫
          (v.naturality f.op.toLoc).inv.toNatTrans.app
            (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
              ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) =
        (v.naturality f.op.toLoc).inv.toNatTrans.app
            ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).snd) ≫
          (v.app ⟨op X⟩).toFunctor.map
            (eqToHom (congrArg ((schemeStack V).toSchPseudofunctor.map
              f.op.toLoc).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) a)))) := by
        calc (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              (eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
                (hR_snd_eq (pt (yoneda.obj P) a)))) ≫
            (v.naturality f.op.toLoc).inv.toNatTrans.app
              (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
                ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩)
          = (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              ((v.app ⟨op T⟩).toFunctor.map (eqToHom (hR_snd_eq (pt (yoneda.obj P) a)))) ≫
            (v.naturality f.op.toLoc).inv.toNatTrans.app
              (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
                ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) :=
            congrArg (· ≫ _) (congrArg _
              (hmapEqToHom (v.app ⟨op T⟩).toFunctor (hR_snd_eq (pt (yoneda.obj P) a))).symm)
        _ = (((v.app ⟨op T⟩).toFunctor ⋙
              (W.toSchPseudofunctor.map f.op.toLoc).toFunctor).map
              (eqToHom (hR_snd_eq (pt (yoneda.obj P) a)))) ≫
            (v.naturality f.op.toLoc).inv.toNatTrans.app
              (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
                ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) :=
            congrArg (· ≫ _) (CategoryTheory.Functor.comp_map
              (v.app ⟨op T⟩).toFunctor
              (W.toSchPseudofunctor.map f.op.toLoc).toFunctor
              (eqToHom (hR_snd_eq (pt (yoneda.obj P) a)))).symm
        _ = (v.naturality f.op.toLoc).inv.toNatTrans.app
              ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).snd) ≫
            (((schemeStack V).toSchPseudofunctor.map f.op.toLoc).toFunctor ⋙
              (v.app ⟨op X⟩).toFunctor).map (eqToHom (hR_snd_eq (pt (yoneda.obj P) a))) :=
            (v.naturality f.op.toLoc).inv.toNatTrans.naturality
              (eqToHom (hR_snd_eq (pt (yoneda.obj P) a)))
        _ = (v.naturality f.op.toLoc).inv.toNatTrans.app
              ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).snd) ≫
            (v.app ⟨op X⟩).toFunctor.map
              (((schemeStack V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
                (eqToHom (hR_snd_eq (pt (yoneda.obj P) a)))) :=
            congrArg _ (CategoryTheory.Functor.comp_map
              ((schemeStack V).toSchPseudofunctor.map f.op.toLoc).toFunctor
              (v.app ⟨op X⟩).toFunctor (eqToHom (hR_snd_eq (pt (yoneda.obj P) a))))
        _ = (v.naturality f.op.toLoc).inv.toNatTrans.app
              ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).snd) ≫
            (v.app ⟨op X⟩).toFunctor.map
              (eqToHom (congrArg ((schemeStack V).toSchPseudofunctor.map
                f.op.toLoc).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) a)))) :=
            congrArg _ (congrArg _ (hmapEqToHom
              ((schemeStack V).toSchPseudofunctor.map f.op.toLoc).toFunctor
              (hR_snd_eq (pt (yoneda.obj P) a))))
      calc (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              (eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
                (hR_snd_eq (pt (yoneda.obj P) a)))) ≫
            (v.naturality f.op.toLoc).inv.toNatTrans.app
              (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
                ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫ w'
          = ((W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              (eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
                (hR_snd_eq (pt (yoneda.obj P) a)))) ≫
            (v.naturality f.op.toLoc).inv.toNatTrans.app
              (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
                ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩)) ≫ w' :=
            (Category.assoc _ _ _).symm
        _ = ((v.naturality f.op.toLoc).inv.toNatTrans.app
              ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).snd) ≫
            (v.app ⟨op X⟩).toFunctor.map
              (eqToHom (congrArg ((schemeStack V).toSchPseudofunctor.map
                f.op.toLoc).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) a))))) ≫ w' :=
            congrArg (· ≫ w') hbase
        _ = (v.naturality f.op.toLoc).inv.toNatTrans.app
              ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).snd) ≫
            (v.app ⟨op X⟩).toFunctor.map
              (eqToHom (congrArg ((schemeStack V).toSchPseudofunctor.map
                f.op.toLoc).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) a)))) ≫ w' :=
            Category.assoc _ _ _
    have hhom_inv' : ∀ {Z : (W.toSchPseudofunctor.obj ⟨op X⟩)}
        (w' : (v.app ⟨op X⟩).toFunctor.obj
            (((schemeStack V).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).snd)) ⟶ Z),
        (v.naturality f.op.toLoc).hom.toNatTrans.app
            ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).snd) ≫
          (v.naturality f.op.toLoc).inv.toNatTrans.app
            ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).snd) ≫ w' = w' := by
      intro Z w'
      simp only [← Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app, Category.id_comp]
    have hEqStar : (g.app ⟨op X⟩).toFunctor.map
          ((((ofPresheafHom e.hom).vcomp (R.bicategoricalEquivalence.hom.vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v))).naturality
              f.op.toLoc).hom.toNatTrans.app a) ≫
        (g.naturality f.op.toLoc).hom.toNatTrans.app
          ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).fst) ≫
        (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).iso.hom) ≫
        (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          (eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) a)))) ≫
        (v.naturality f.op.toLoc).inv.toNatTrans.app
          (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
            ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫
        (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a)) =
      (R.objOf (e.hom.app (op X) (pt (yoneda.obj P)
          (((schemeStack P).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a)))).iso.hom ≫
        eqToHom (congrArg (v.app ⟨op X⟩).toFunctor.obj (hR_snd_eq
          (pt (yoneda.obj P) (((schemeStack P).toSchPseudofunctor.map
            f.op.toLoc).toFunctor.obj a)))) := by
      have hsnd2 : ((R.naturality f.op).hom.app
            (show ULift.{u + 1} (Discrete (R.space.obj (op T))) from
              ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩)).snd =
          eqToHom (pt_injective (show pt (yoneda.obj V)
              ((R.objOf (R.space.map f.op (e.hom.app (op T) (pt (yoneda.obj P) a)))).snd) =
            pt (yoneda.obj V) (((schemeStack V).toSchPseudofunctor.map
              f.op.toLoc).toFunctor.obj
                ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).snd)) from by
            have e1 : pt (yoneda.obj V)
                ((R.objOf (R.space.map f.op (e.hom.app (op T) (pt (yoneda.obj P) a)))).snd) =
              pt (yoneda.obj P) (((schemeStack P).toSchPseudofunctor.map
                f.op.toLoc).toFunctor.obj a) ≫ gP := by
              rw [← hpt_eq]
              exact hR_snd_pt _
            simp only [e1, hpt_restr, hR_snd_pt, Category.assoc])) := hsub _ _
      trans eqToHom (congrArg (g.app ⟨op X⟩).toFunctor.obj hXfst) ≫
            (g.app ⟨op X⟩).toFunctor.map
              (((R.naturality f.op).hom.app (show ULift.{u + 1}
                (Discrete (R.space.obj (op T))) from
                  ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩)).fst) ≫
            (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g v f.op).obj
              (R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a)))).iso.hom) ≫
            (v.naturality f.op.toLoc).hom.toNatTrans.app
              ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).snd) ≫
            (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              (eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
                (hR_snd_eq (pt (yoneda.obj P) a)))) ≫
            (v.naturality f.op.toLoc).inv.toNatTrans.app
              (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
                ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫
            (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a))
      · show (g.app ⟨op X⟩).toFunctor.map
              ((((ofPresheafHom e.hom).vcomp (R.bicategoricalEquivalence.hom.vcomp
                (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v))).naturality
                  f.op.toLoc).hom.toNatTrans.app a) ≫
            (g.naturality f.op.toLoc).hom.toNatTrans.app
              ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).fst) ≫
            (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).iso.hom) ≫
            (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              (eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
                (hR_snd_eq (pt (yoneda.obj P) a)))) ≫
            (v.naturality f.op.toLoc).inv.toNatTrans.app
              (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
                ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫
            (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a)) =
          eqToHom (congrArg (g.app ⟨op X⟩).toFunctor.obj hXfst) ≫
            (g.app ⟨op X⟩).toFunctor.map
              (((R.naturality f.op).hom.app (show ULift.{u + 1}
                (Discrete (R.space.obj (op T))) from
                  ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩)).fst) ≫
            (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g v f.op).obj
              (R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a)))).iso.hom) ≫
            (v.naturality f.op.toLoc).hom.toNatTrans.app
              ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).snd) ≫
            (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              (eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
                (hR_snd_eq (pt (yoneda.obj P) a)))) ≫
            (v.naturality f.op.toLoc).inv.toNatTrans.app
              (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
                ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫
            (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a))
        have stepC : ((eqToHom (congrArg (g.app ⟨op X⟩).toFunctor.obj hXfst) ≫ (g.app ⟨op X⟩).toFunctor.map (((R.naturality f.op).hom.app (show ULift.{u + 1} (Discrete (R.space.obj (op T))) from ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩)).fst)) ≫ ((g.naturality f.op.toLoc).hom.toNatTrans.app ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).fst) ≫ (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).iso.hom) ≫ (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) a)))) ≫ (v.naturality f.op.toLoc).inv.toNatTrans.app (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a)))) =
          ((eqToHom (congrArg (g.app ⟨op X⟩).toFunctor.obj hXfst) ≫ (g.app ⟨op X⟩).toFunctor.map (((R.naturality f.op).hom.app (show ULift.{u + 1} (Discrete (R.space.obj (op T))) from ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩)).fst)) ≫ ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g v f.op).obj (R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a)))).iso.hom) ≫ (v.naturality f.op.toLoc).hom.toNatTrans.app ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).snd) ≫ (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) a)))) ≫ (v.naturality f.op.toLoc).inv.toNatTrans.app (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a)))) :=
          congrArg _ (hgnatrestr (w' := ((W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) a)))) ≫ (v.naturality f.op.toLoc).inv.toNatTrans.app (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a)))))
        trans (g.app ⟨op X⟩).toFunctor.map (eqToHom hXfst ≫ (((R.naturality f.op).hom.app (show ULift.{u + 1} (Discrete (R.space.obj (op T))) from ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩)).fst)) ≫ ((g.naturality f.op.toLoc).hom.toNatTrans.app ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).fst) ≫ (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).iso.hom) ≫ (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) a)))) ≫ (v.naturality f.op.toLoc).inv.toNatTrans.app (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a)))
        · exact congrArg (fun w => w ≫ ((g.naturality f.op.toLoc).hom.toNatTrans.app ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).fst) ≫ (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).iso.hom) ≫ (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) a)))) ≫ (v.naturality f.op.toLoc).inv.toNatTrans.app (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a)))) (congrArg (g.app ⟨op X⟩).toFunctor.map hEqC0)
        trans ((eqToHom (congrArg (g.app ⟨op X⟩).toFunctor.obj hXfst) ≫ (g.app ⟨op X⟩).toFunctor.map (((R.naturality f.op).hom.app (show ULift.{u + 1} (Discrete (R.space.obj (op T))) from ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩)).fst)) ≫ ((g.naturality f.op.toLoc).hom.toNatTrans.app ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).fst) ≫ (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).iso.hom) ≫ (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) a)))) ≫ (v.naturality f.op.toLoc).inv.toNatTrans.app (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a))))
        · exact congrArg (fun w => w ≫ ((g.naturality f.op.toLoc).hom.toNatTrans.app ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).fst) ≫ (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).iso.hom) ≫ (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) a)))) ≫ (v.naturality f.op.toLoc).inv.toNatTrans.app (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a)))) (((g.app ⟨op X⟩).toFunctor.map_comp (eqToHom hXfst) (((R.naturality f.op).hom.app (show ULift.{u + 1} (Discrete (R.space.obj (op T))) from ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩)).fst)).trans (congrArg (· ≫ ((g.app ⟨op X⟩).toFunctor.map (((R.naturality f.op).hom.app (show ULift.{u + 1} (Discrete (R.space.obj (op T))) from ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩)).fst))) (hmapEqToHom (g.app ⟨op X⟩).toFunctor hXfst)))
        trans ((eqToHom (congrArg (g.app ⟨op X⟩).toFunctor.obj hXfst) ≫ (g.app ⟨op X⟩).toFunctor.map (((R.naturality f.op).hom.app (show ULift.{u + 1} (Discrete (R.space.obj (op T))) from ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩)).fst)) ≫ ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g v f.op).obj (R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a)))).iso.hom) ≫ (v.naturality f.op.toLoc).hom.toNatTrans.app ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).snd) ≫ (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) a)))) ≫ (v.naturality f.op.toLoc).inv.toNatTrans.app (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a))))
        · exact stepC
        · exact Category.assoc _ _ _
      · trans eqToHom (congrArg (g.app ⟨op X⟩).toFunctor.obj hXfst) ≫
            ((R.objOf (R.space.map f.op (e.hom.app (op T) (pt (yoneda.obj P) a)))).iso.hom) ≫
            (v.app ⟨op X⟩).toFunctor.map
              (((R.naturality f.op).hom.app (show ULift.{u + 1}
                (Discrete (R.space.obj (op T))) from
                  ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩)).snd) ≫
            (v.naturality f.op.toLoc).hom.toNatTrans.app
              ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).snd) ≫
            (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              (eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
                (hR_snd_eq (pt (yoneda.obj P) a)))) ≫
            (v.naturality f.op.toLoc).inv.toNatTrans.app
              (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
                ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫
            (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a))
        · show eqToHom (congrArg (g.app ⟨op X⟩).toFunctor.obj hXfst) ≫
              (g.app ⟨op X⟩).toFunctor.map
                (((R.naturality f.op).hom.app (show ULift.{u + 1}
                  (Discrete (R.space.obj (op T))) from
                    ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩)).fst) ≫
              (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g v f.op).obj
                (R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a)))).iso.hom) ≫
              (v.naturality f.op.toLoc).hom.toNatTrans.app
                ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).snd) ≫
              (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
                (eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
                  (hR_snd_eq (pt (yoneda.obj P) a)))) ≫
              (v.naturality f.op.toLoc).inv.toNatTrans.app
                (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
                  ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫
              (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a)) =
            eqToHom (congrArg (g.app ⟨op X⟩).toFunctor.obj hXfst) ≫
              ((R.objOf (R.space.map f.op (e.hom.app (op T) (pt (yoneda.obj P) a)))).iso.hom) ≫
              (v.app ⟨op X⟩).toFunctor.map
                (((R.naturality f.op).hom.app (show ULift.{u + 1}
                  (Discrete (R.space.obj (op T))) from
                    ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩)).snd) ≫
              (v.naturality f.op.toLoc).hom.toNatTrans.app
                ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).snd) ≫
              (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
                (eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
                  (hR_snd_eq (pt (yoneda.obj P) a)))) ≫
              (v.naturality f.op.toLoc).inv.toNatTrans.app
                (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
                  ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫
              (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a))
          exact congrArg (fun w => eqToHom (congrArg (g.app ⟨op X⟩).toFunctor.obj hXfst) ≫ w) (hrw' (w' := ((v.naturality f.op.toLoc).hom.toNatTrans.app ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).snd) ≫ (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) a)))) ≫ (v.naturality f.op.toLoc).inv.toNatTrans.app (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a)))))
        · trans eqToHom (congrArg (g.app ⟨op X⟩).toFunctor.obj hXfst) ≫
              ((R.objOf (R.space.map f.op (e.hom.app (op T) (pt (yoneda.obj P) a)))).iso.hom) ≫
              (v.app ⟨op X⟩).toFunctor.map
                (((R.naturality f.op).hom.app (show ULift.{u + 1}
                  (Discrete (R.space.obj (op T))) from
                    ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩)).snd) ≫
              (v.app ⟨op X⟩).toFunctor.map
                (eqToHom (congrArg ((schemeStack V).toSchPseudofunctor.map
                  f.op.toLoc).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) a)))) ≫
              (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a))
          · show eqToHom (congrArg (g.app ⟨op X⟩).toFunctor.obj hXfst) ≫
                ((R.objOf (R.space.map f.op (e.hom.app (op T) (pt (yoneda.obj P) a)))).iso.hom) ≫
                (v.app ⟨op X⟩).toFunctor.map
                  (((R.naturality f.op).hom.app (show ULift.{u + 1}
                    (Discrete (R.space.obj (op T))) from
                      ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩)).snd) ≫
                (v.naturality f.op.toLoc).hom.toNatTrans.app
                  ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).snd) ≫
                (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
                  (eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
                    (hR_snd_eq (pt (yoneda.obj P) a)))) ≫
                (v.naturality f.op.toLoc).inv.toNatTrans.app
                  (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
                    ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫
                (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a)) =
              eqToHom (congrArg (g.app ⟨op X⟩).toFunctor.obj hXfst) ≫
                ((R.objOf (R.space.map f.op (e.hom.app (op T) (pt (yoneda.obj P) a)))).iso.hom) ≫
                (v.app ⟨op X⟩).toFunctor.map
                  (((R.naturality f.op).hom.app (show ULift.{u + 1}
                    (Discrete (R.space.obj (op T))) from
                      ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩)).snd) ≫
                (v.app ⟨op X⟩).toFunctor.map
                  (eqToHom (congrArg ((schemeStack V).toSchPseudofunctor.map
                    f.op.toLoc).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) a)))) ≫
                (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a))
            exact (congrArg (fun w => eqToHom (congrArg (g.app ⟨op X⟩).toFunctor.obj hXfst) ≫ ((R.objOf (R.space.map f.op (e.hom.app (op T) (pt (yoneda.obj P) a)))).iso.hom) ≫ (v.app ⟨op X⟩).toFunctor.map (((R.naturality f.op).hom.app (show ULift.{u + 1} (Discrete (R.space.obj (op T))) from ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩)).snd) ≫ (v.naturality f.op.toLoc).hom.toNatTrans.app ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).snd) ≫ w) (hnat_inv' (w' := (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a))))).trans
              (congrArg (fun w => eqToHom (congrArg (g.app ⟨op X⟩).toFunctor.obj hXfst) ≫ ((R.objOf (R.space.map f.op (e.hom.app (op T) (pt (yoneda.obj P) a)))).iso.hom) ≫ (v.app ⟨op X⟩).toFunctor.map (((R.naturality f.op).hom.app (show ULift.{u + 1} (Discrete (R.space.obj (op T))) from ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩)).snd) ≫ w) (hhom_inv' (w' := (v.app ⟨op X⟩).toFunctor.map (eqToHom (congrArg ((schemeStack V).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) a)))) ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a)))))
          · show eqToHom (congrArg (g.app ⟨op X⟩).toFunctor.obj hXfst) ≫
                ((R.objOf (R.space.map f.op (e.hom.app (op T) (pt (yoneda.obj P) a)))).iso.hom) ≫
                (v.app ⟨op X⟩).toFunctor.map
                  (((R.naturality f.op).hom.app (show ULift.{u + 1}
                    (Discrete (R.space.obj (op T))) from
                      ⟨⟨e.hom.app (op T) (pt (yoneda.obj P) a)⟩⟩)).snd) ≫
                (v.app ⟨op X⟩).toFunctor.map
                  (eqToHom (congrArg ((schemeStack V).toSchPseudofunctor.map
                    f.op.toLoc).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) a)))) ≫
                (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a)) =
              (R.objOf (e.hom.app (op X) (pt (yoneda.obj P)
                  (((schemeStack P).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a)))).iso.hom ≫
                eqToHom (congrArg (v.app ⟨op X⟩).toFunctor.obj (hR_snd_eq
                  (pt (yoneda.obj P) (((schemeStack P).toSchPseudofunctor.map
                    f.op.toLoc).toFunctor.obj a))))
            have hXsnd : (R.objOf (e.hom.app (op X) (pt (yoneda.obj P)
                  (((schemeStack P).toSchPseudofunctor.map
                    f.op.toLoc).toFunctor.obj a)))).snd =
                (R.objOf (R.space.map f.op
                  (e.hom.app (op T) (pt (yoneda.obj P) a)))).snd :=
              congrArg (fun z => (R.objOf z).snd) hpt_eq
            have hwgen : ∀ (y1 y2 : R.space.obj (op X)) (h : y1 = y2),
                (g.app ⟨op X⟩).toFunctor.map
                    ((eqToIso (congrArg (fun z => (R.objOf z).fst) h)).hom) ≫
                  ((R.objOf y2).iso.hom) =
                ((R.objOf y1).iso.hom) ≫
                  (v.app ⟨op X⟩).toFunctor.map
                    ((eqToIso (congrArg (fun z => (R.objOf z).snd) h)).hom) := by
              intro y1 y2 h
              cases h
              simp only [heqIsoHom, eqToHom_refl, CategoryTheory.Functor.map_id,
                Category.id_comp, Category.comp_id]
            have hwθ : (g.app ⟨op X⟩).toFunctor.map ((eqToIso hXfst).hom) ≫
                  ((R.objOf (R.space.map f.op
                    (e.hom.app (op T) (pt (yoneda.obj P) a)))).iso.hom) =
                ((R.objOf (e.hom.app (op X) (pt (yoneda.obj P)
                    (((schemeStack P).toSchPseudofunctor.map
                      f.op.toLoc).toFunctor.obj a)))).iso.hom) ≫
                  (v.app ⟨op X⟩).toFunctor.map ((eqToIso hXsnd).hom) :=
              hwgen _ _ hpt_eq
            have hθ' : eqToHom (congrArg (g.app ⟨op X⟩).toFunctor.obj hXfst) ≫
                  ((R.objOf (R.space.map f.op
                    (e.hom.app (op T) (pt (yoneda.obj P) a)))).iso.hom) =
                ((R.objOf (e.hom.app (op X) (pt (yoneda.obj P)
                    (((schemeStack P).toSchPseudofunctor.map
                      f.op.toLoc).toFunctor.obj a)))).iso.hom) ≫
                  eqToHom (congrArg (v.app ⟨op X⟩).toFunctor.obj hXsnd) := by
              rw [← hmapEqToHom, ← hmapEqToHom, ← heqIsoHom, ← heqIsoHom]
              exact hwθ
            have hθ'' : ∀ {Z : (W.toSchPseudofunctor.obj ⟨op X⟩)}
                (w' : (v.app ⟨op X⟩).toFunctor.obj
                    ((R.objOf (R.space.map f.op
                      (e.hom.app (op T) (pt (yoneda.obj P) a)))).snd) ⟶ Z),
                eqToHom (congrArg (g.app ⟨op X⟩).toFunctor.obj hXfst) ≫
                  ((R.objOf (R.space.map f.op
                    (e.hom.app (op T) (pt (yoneda.obj P) a)))).iso.hom) ≫ w' =
                ((R.objOf (e.hom.app (op X) (pt (yoneda.obj P)
                    (((schemeStack P).toSchPseudofunctor.map
                      f.op.toLoc).toFunctor.obj a)))).iso.hom) ≫
                  eqToHom (congrArg (v.app ⟨op X⟩).toFunctor.obj hXsnd) ≫ w' := by
              intro Z w'
              exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ w') hθ')).trans
                (Category.assoc _ _ _)
            have hsnd2eq : ((R.objOf (R.space.map f.op (e.hom.app (op T) (pt (yoneda.obj P) a)))).snd) =
                ((schemeStack V).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
                  ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).snd) :=
              pt_injective (show pt (yoneda.obj V)
                  ((R.objOf (R.space.map f.op (e.hom.app (op T) (pt (yoneda.obj P) a)))).snd) =
                pt (yoneda.obj V) (((schemeStack V).toSchPseudofunctor.map
                  f.op.toLoc).toFunctor.obj
                    ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).snd)) from by
                have e1 : pt (yoneda.obj V)
                    ((R.objOf (R.space.map f.op (e.hom.app (op T) (pt (yoneda.obj P) a)))).snd) =
                  pt (yoneda.obj P) (((schemeStack P).toSchPseudofunctor.map
                    f.op.toLoc).toFunctor.obj a) ≫ gP := by
                  rw [← hpt_eq]
                  exact hR_snd_pt _
                simp only [e1, hpt_restr, hR_snd_pt, Category.assoc])
            exact (congrArg (fun w => eqToHom (congrArg (g.app ⟨op X⟩).toFunctor.obj hXfst) ≫ ((R.objOf (R.space.map f.op (e.hom.app (op T) (pt (yoneda.obj P) a)))).iso.hom) ≫ w ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom (congrArg ((schemeStack V).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) a)))) ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a))) (congrArg (v.app ⟨op X⟩).toFunctor.map hsnd2)).trans
              ((hθ'' (w' := (v.app ⟨op X⟩).toFunctor.map (eqToHom hsnd2eq) ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom (congrArg ((schemeStack V).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) a)))) ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a)))).trans
                (congrArg (fun w => ((R.objOf (e.hom.app (op X) (pt (yoneda.obj P) (((schemeStack P).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a)))).iso.hom) ≫ w) (show eqToHom (congrArg (v.app ⟨op X⟩).toFunctor.obj hXsnd) ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom hsnd2eq) ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom (congrArg ((schemeStack V).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) a)))) ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a)) = eqToHom (congrArg (v.app ⟨op X⟩).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) (((schemeStack P).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a)))) from by rw [hmapEqToHom, hmapEqToHom, hmapEqToHom, eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_trans])))
    have hgnatμ : (g.app ⟨op X⟩).toFunctor.map
          ((W'.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            ((μ.app ⟨op T⟩).toNatTrans.app a)) ≫
        (g.naturality f.op.toLoc).hom.toNatTrans.app ((vP.app ⟨op T⟩).toFunctor.obj a) =
      (g.naturality f.op.toLoc).hom.toNatTrans.app
          ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).fst) ≫
        (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          ((g.app ⟨op T⟩).toFunctor.map ((μ.app ⟨op T⟩).toNatTrans.app a)) :=
      (g.naturality f.op.toLoc).hom.toNatTrans.naturality _
    have hgnatμ' : ∀ {Z : (W.toSchPseudofunctor.obj ⟨op X⟩)}
        (w' : (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            ((g.app ⟨op T⟩).toFunctor.obj ((vP.app ⟨op T⟩).toFunctor.obj a)) ⟶ Z),
        (g.app ⟨op X⟩).toFunctor.map
            ((W'.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              ((μ.app ⟨op T⟩).toNatTrans.app a)) ≫
          (g.naturality f.op.toLoc).hom.toNatTrans.app ((vP.app ⟨op T⟩).toFunctor.obj a) ≫ w' =
        (g.naturality f.op.toLoc).hom.toNatTrans.app
            ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).fst) ≫
          (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            ((g.app ⟨op T⟩).toFunctor.map ((μ.app ⟨op T⟩).toNatTrans.app a)) ≫ w' := by
      intro Z w'
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ w') hgnatμ)).trans
        (Category.assoc _ _ _)
    apply (cancel_epi ((g.app ⟨op X⟩).toFunctor.map
      ((μ.app ⟨op X⟩).toNatTrans.app
        (((schemeStack P).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a)))).mp
    rw [hαeq']
    symm
    trans (((g.app ⟨op X⟩).toFunctor.map ((μ.app ⟨op X⟩).toNatTrans.app (((schemeStack P).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a)) ≫ (g.app ⟨op X⟩).toFunctor.map ((vP.naturality f.op.toLoc).hom.toNatTrans.app a)) ≫ (g.naturality f.op.toLoc).hom.toNatTrans.app ((vP.app ⟨op T⟩).toFunctor.obj a) ≫ (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (αobj a).hom ≫ (v.naturality f.op.toLoc).inv.toNatTrans.app (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a)))
    · simp only [Category.assoc] <;> exact rfl
    · trans (((g.app ⟨op X⟩).toFunctor.map (((μ.app ⟨op X⟩).toNatTrans.app (((schemeStack P).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a)) ≫ ((vP.naturality f.op.toLoc).hom.toNatTrans.app a))) ≫ (g.naturality f.op.toLoc).hom.toNatTrans.app ((vP.app ⟨op T⟩).toFunctor.obj a) ≫ (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (αobj a).hom ≫ (v.naturality f.op.toLoc).inv.toNatTrans.app (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a)))
      · rw [← CategoryTheory.Functor.map_comp]
      · trans (((g.app ⟨op X⟩).toFunctor.map (((((ofPresheafHom e.hom).vcomp (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v))).naturality f.op.toLoc).hom.toNatTrans.app a) ≫ ((W'.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((μ.app ⟨op T⟩).toNatTrans.app a)))) ≫ (g.naturality f.op.toLoc).hom.toNatTrans.app ((vP.app ⟨op T⟩).toFunctor.obj a) ≫ (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (αobj a).hom ≫ (v.naturality f.op.toLoc).inv.toNatTrans.app (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a)))
        · rw [hEqM] <;> exact rfl
        · trans (((g.app ⟨op X⟩).toFunctor.map ((((ofPresheafHom e.hom).vcomp (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v))).naturality f.op.toLoc).hom.toNatTrans.app a) ≫ (g.app ⟨op X⟩).toFunctor.map ((W'.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((μ.app ⟨op T⟩).toNatTrans.app a))) ≫ (g.naturality f.op.toLoc).hom.toNatTrans.app ((vP.app ⟨op T⟩).toFunctor.obj a) ≫ (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (αobj a).hom ≫ (v.naturality f.op.toLoc).inv.toNatTrans.app (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a)))
          · exact congrArg (fun w => w ≫ (g.naturality f.op.toLoc).hom.toNatTrans.app ((vP.app ⟨op T⟩).toFunctor.obj a) ≫ (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (αobj a).hom ≫ (v.naturality f.op.toLoc).inv.toNatTrans.app (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a))) (CategoryTheory.Functor.map_comp _ _ _)
          · trans ((g.app ⟨op X⟩).toFunctor.map ((((ofPresheafHom e.hom).vcomp (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v))).naturality f.op.toLoc).hom.toNatTrans.app a) ≫ ((g.app ⟨op X⟩).toFunctor.map ((W'.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((μ.app ⟨op T⟩).toNatTrans.app a)) ≫ (g.naturality f.op.toLoc).hom.toNatTrans.app ((vP.app ⟨op T⟩).toFunctor.obj a)) ≫ (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (αobj a).hom ≫ (v.naturality f.op.toLoc).inv.toNatTrans.app (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a)))
            · simp only [Category.assoc] <;> exact rfl
            · trans ((g.app ⟨op X⟩).toFunctor.map ((((ofPresheafHom e.hom).vcomp (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v))).naturality f.op.toLoc).hom.toNatTrans.app a) ≫ (((g.naturality f.op.toLoc).hom.toNatTrans.app ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).fst) ≫ (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((g.app ⟨op T⟩).toFunctor.map ((μ.app ⟨op T⟩).toNatTrans.app a))) ≫ (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (αobj a).hom ≫ (v.naturality f.op.toLoc).inv.toNatTrans.app (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a))))
              · simp only [Category.assoc]
                rw [hgnatμ']
                simp only [Category.assoc]
                exact congrArg (fun w => ((g.app ⟨op X⟩).toFunctor.map ((((ofPresheafHom e.hom).vcomp (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v))).naturality f.op.toLoc).hom.toNatTrans.app a)) ≫ w) (Category.assoc _ _ _).symm
              · trans ((g.app ⟨op X⟩).toFunctor.map ((((ofPresheafHom e.hom).vcomp (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v))).naturality f.op.toLoc).hom.toNatTrans.app a) ≫ (g.naturality f.op.toLoc).hom.toNatTrans.app ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).fst) ≫ (((W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((g.app ⟨op T⟩).toFunctor.map ((μ.app ⟨op T⟩).toNatTrans.app a)) ≫ (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (αobj a).hom) ≫ (v.naturality f.op.toLoc).inv.toNatTrans.app (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a))))
                · exact congrArg (fun w => ((g.app ⟨op X⟩).toFunctor.map ((((ofPresheafHom e.hom).vcomp (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v))).naturality f.op.toLoc).hom.toNatTrans.app a)) ≫ w) ((Category.assoc _ _ _).trans (congrArg (fun u => (g.naturality f.op.toLoc).hom.toNatTrans.app ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).fst) ≫ u) (Category.assoc _ _ _).symm))
                · trans ((g.app ⟨op X⟩).toFunctor.map ((((ofPresheafHom e.hom).vcomp (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v))).naturality f.op.toLoc).hom.toNatTrans.app a) ≫ (g.naturality f.op.toLoc).hom.toNatTrans.app ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).fst) ≫ (((W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (((g.app ⟨op T⟩).toFunctor.map ((μ.app ⟨op T⟩).toNatTrans.app a)) ≫ (αobj a).hom)) ≫ (v.naturality f.op.toLoc).inv.toNatTrans.app (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a))))
                  · rw [← CategoryTheory.Functor.map_comp]
                  · trans ((g.app ⟨op X⟩).toFunctor.map ((((ofPresheafHom e.hom).vcomp (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v))).naturality f.op.toLoc).hom.toNatTrans.app a) ≫ (g.naturality f.op.toLoc).hom.toNatTrans.app ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).fst) ≫ (((W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).iso.hom) ≫ (eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) a)))))) ≫ (v.naturality f.op.toLoc).inv.toNatTrans.app (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a))))
                    · exact congrArg (fun w => ((g.app ⟨op X⟩).toFunctor.map ((((ofPresheafHom e.hom).vcomp (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v))).naturality f.op.toLoc).hom.toNatTrans.app a)) ≫ (g.naturality f.op.toLoc).hom.toNatTrans.app ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).fst) ≫ ((W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map w ≫ (v.naturality f.op.toLoc).inv.toNatTrans.app (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a)))) (hαeq' a)
                    · trans ((g.app ⟨op X⟩).toFunctor.map ((((ofPresheafHom e.hom).vcomp (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v))).naturality f.op.toLoc).hom.toNatTrans.app a) ≫ (g.naturality f.op.toLoc).hom.toNatTrans.app ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).fst) ≫ (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).iso.hom) ≫ (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj (hR_snd_eq (pt (yoneda.obj P) a)))) ≫ (v.naturality f.op.toLoc).inv.toNatTrans.app (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a)))
                      · exact (congrArg (fun w => ((g.app ⟨op X⟩).toFunctor.map ((((ofPresheafHom e.hom).vcomp (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v))).naturality f.op.toLoc).hom.toNatTrans.app a)) ≫ (g.naturality f.op.toLoc).hom.toNatTrans.app ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).fst) ≫ (w ≫ (v.naturality f.op.toLoc).inv.toNatTrans.app (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩) ≫ (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a)))) (CategoryTheory.Functor.map_comp _ _ _)).trans (congrArg (fun w => ((g.app ⟨op X⟩).toFunctor.map ((((ofPresheafHom e.hom).vcomp (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v))).naturality f.op.toLoc).hom.toNatTrans.app a)) ≫ (g.naturality f.op.toLoc).hom.toNatTrans.app ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).fst) ≫ w) (Category.assoc _ _ _))
                      · exact hEqStar
  let ψobj : ∀ {T : Scheme.{u}}
      (c : Limits.CategoricalPullback (vP.app ⟨op T⟩).toFunctor (vP.app ⟨op T⟩).toFunctor),
      Limits.CategoricalPullback (v.app ⟨op T⟩).toFunctor (v.app ⟨op T⟩).toFunctor :=
    fun {T} c => ⟨(show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
        ⟨⟨pt (yoneda.obj P) c.fst ≫ gP⟩⟩),
      (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
        ⟨⟨pt (yoneda.obj P) c.snd ≫ gP⟩⟩),
      (αobj c.fst).symm ≪≫ (g.app ⟨op T⟩).toFunctor.mapIso c.iso ≪≫ αobj c.snd⟩
  have hψobj_iso : ∀ {T : Scheme.{u}}
      (c : Limits.CategoricalPullback (vP.app ⟨op T⟩).toFunctor (vP.app ⟨op T⟩).toFunctor),
      (ψobj c).iso = (αobj c.fst).symm ≪≫ (g.app ⟨op T⟩).toFunctor.mapIso c.iso ≪≫
        αobj c.snd := fun c => rfl
  have hψiso : ∀ {T : Scheme.{u}}
      {c d : Limits.CategoricalPullback (vP.app ⟨op T⟩).toFunctor (vP.app ⟨op T⟩).toFunctor},
      Nonempty (c ≅ d) → Nonempty (ψobj c ≅ ψobj d) := by
    intro T c d ⟨e⟩
    obtain ⟨a1, a2, φ1⟩ := c
    obtain ⟨b1, b2, φ2⟩ := d
    have hf : a1 = b1 :=
      pt_injective (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj P) e.hom.fst)
    have hs : a2 = b2 :=
      pt_injective (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj P) e.hom.snd)
    subst hf
    subst hs
    have hw := e.hom.w
    rw [hsub e.hom.fst (𝟙 _), hsub e.hom.snd (𝟙 _)] at hw
    simp only [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at hw
    refine ⟨Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩
    show (v.app ⟨op T⟩).toFunctor.map (Iso.refl _).hom ≫ (ψobj ⟨a1, a2, φ2⟩).iso.hom =
      (ψobj ⟨a1, a2, φ1⟩).iso.hom ≫ (v.app ⟨op T⟩).toFunctor.map (Iso.refl _).hom
    rw [hψobj_iso, hψobj_iso]
    simp [hw]
  have hswapIsoV : ∀ {T : Scheme.{u}}
      {c d : Limits.CategoricalPullback (v.app ⟨op T⟩).toFunctor (v.app ⟨op T⟩).toFunctor}
      (e : c ≅ d),
      (⟨c.snd, c.fst, c.iso.symm⟩ :
        Limits.CategoricalPullback (v.app ⟨op T⟩).toFunctor (v.app ⟨op T⟩).toFunctor) ≅
        ⟨d.snd, d.fst, d.iso.symm⟩ := by
    intro T c d e
    refine Limits.CategoricalPullback.mkIso
      ((Limits.CategoricalPullback.π₂ _ _).mapIso e) ((Limits.CategoricalPullback.π₁ _ _).mapIso e) ?_
    change (v.app ⟨op T⟩).toFunctor.map e.hom.snd ≫ d.iso.inv =
      c.iso.inv ≫ (v.app ⟨op T⟩).toFunctor.map e.hom.fst
    have hw := e.hom.w
    rw [← cancel_epi c.iso.hom, ← cancel_mono d.iso.hom]
    simp [Category.assoc, hw]
  have hψswap : ∀ {T : Scheme.{u}}
      (c : Limits.CategoricalPullback (vP.app ⟨op T⟩).toFunctor (vP.app ⟨op T⟩).toFunctor),
      ψobj ⟨c.snd, c.fst, c.iso.symm⟩ ≅
        (⟨(ψobj c).snd, (ψobj c).fst, (ψobj c).iso.symm⟩ :
          Limits.CategoricalPullback (v.app ⟨op T⟩).toFunctor (v.app ⟨op T⟩).toFunctor) := by
    intro T c
    refine Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
    show (v.app ⟨op T⟩).toFunctor.map (Iso.refl _).hom ≫ (ψobj c).iso.symm.hom =
      (ψobj ⟨c.snd, c.fst, c.iso.symm⟩).iso.hom ≫ (v.app ⟨op T⟩).toFunctor.map (Iso.refl _).hom
    rw [hψobj_iso, hψobj_iso]
    simp [Category.assoc]
  have hcompIsoV : ∀ {T : Scheme.{u}}
      {c₁ c₂ d₁ d₂ : Limits.CategoricalPullback (v.app ⟨op T⟩).toFunctor (v.app ⟨op T⟩).toFunctor}
      (h : c₁.snd = c₂.fst) (h' : d₁.snd = d₂.fst) (e₁ : c₁ ≅ d₁) (e₂ : c₂ ≅ d₂),
      (⟨c₁.fst, c₂.snd, c₁.iso ≪≫ eqToIso (congrArg (v.app ⟨op T⟩).toFunctor.obj h) ≪≫
          c₂.iso⟩ : Limits.CategoricalPullback (v.app ⟨op T⟩).toFunctor
          (v.app ⟨op T⟩).toFunctor) ≅
        ⟨d₁.fst, d₂.snd, d₁.iso ≪≫ eqToIso (congrArg (v.app ⟨op T⟩).toFunctor.obj h') ≪≫
          d₂.iso⟩ := by
    intro T c₁ c₂ d₁ d₂ h h' e₁ e₂
    have hmapEq : ∀ {X Y : (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩} (p : X = Y),
        (v.app ⟨op T⟩).toFunctor.map (eqToHom p) =
          eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj p) := by
      intro X Y p
      cases p
      simp
    have hsnd : e₁.hom.snd = eqToHom (pt_injective (Pseudofunctor.ofPresheaf.eq_of_hom
        (P := yoneda.obj V) e₁.hom.snd)) := hsub _ _
    have hfste : e₂.hom.fst = eqToHom (pt_injective (Pseudofunctor.ofPresheaf.eq_of_hom
        (P := yoneda.obj V) e₂.hom.fst)) := hsub _ _
    have h1 : (v.app ⟨op T⟩).toFunctor.map e₁.hom.snd =
        eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
          (pt_injective (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V) e₁.hom.snd))) :=
      (congrArg (v.app ⟨op T⟩).toFunctor.map hsnd).trans (hmapEq _)
    have h2 : (v.app ⟨op T⟩).toFunctor.map e₂.hom.fst =
        eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
          (pt_injective (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V) e₂.hom.fst))) :=
      (congrArg (v.app ⟨op T⟩).toFunctor.map hfste).trans (hmapEq _)
    have hmidEq : (v.app ⟨op T⟩).toFunctor.map e₁.hom.snd ≫
          eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj h') =
        eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj h) ≫
          (v.app ⟨op T⟩).toFunctor.map e₂.hom.fst :=
      calc (v.app ⟨op T⟩).toFunctor.map e₁.hom.snd ≫
            eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj h')
          = eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
              (pt_injective (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V)
                e₁.hom.snd))) ≫
              eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj h') :=
            congrArg (· ≫ _) h1
        _ = eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj (h.trans
              (pt_injective (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V)
                e₂.hom.fst)))) :=
            (eqToHom_trans _ _).trans rfl
        _ = eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj h) ≫
              eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
                (pt_injective (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V)
                  e₂.hom.fst))) :=
            (eqToHom_trans _ _).symm
        _ = eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj h) ≫
              (v.app ⟨op T⟩).toFunctor.map e₂.hom.fst :=
            congrArg (eqToHom _ ≫ ·) h2.symm
    refine Limits.CategoricalPullback.mkIso
      ((Limits.CategoricalPullback.π₁ _ _).mapIso e₁) ((Limits.CategoricalPullback.π₂ _ _).mapIso e₂) ?_
    change (v.app ⟨op T⟩).toFunctor.map e₁.hom.fst ≫
        (d₁.iso.hom ≫ eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj h') ≫ d₂.iso.hom) =
      (c₁.iso.hom ≫ eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj h) ≫ c₂.iso.hom) ≫
        (v.app ⟨op T⟩).toFunctor.map e₂.hom.snd
    have hw1 := e₁.hom.w
    have hw2 := e₂.hom.w
    calc (v.app ⟨op T⟩).toFunctor.map e₁.hom.fst ≫
          (d₁.iso.hom ≫ eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj h') ≫ d₂.iso.hom)
        = ((v.app ⟨op T⟩).toFunctor.map e₁.hom.fst ≫ d₁.iso.hom) ≫
            (eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj h') ≫ d₂.iso.hom) := by
          simp only [Category.assoc]
      _ = (c₁.iso.hom ≫ (v.app ⟨op T⟩).toFunctor.map e₁.hom.snd) ≫
            (eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj h') ≫ d₂.iso.hom) := by
          rw [hw1]
      _ = c₁.iso.hom ≫ (((v.app ⟨op T⟩).toFunctor.map e₁.hom.snd ≫
            eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj h')) ≫ d₂.iso.hom) := by
          simp only [Category.assoc]
      _ = c₁.iso.hom ≫ ((eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj h) ≫
            (v.app ⟨op T⟩).toFunctor.map e₂.hom.fst) ≫ d₂.iso.hom) := by
          rw [hmidEq]
      _ = c₁.iso.hom ≫ (eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj h) ≫
            ((v.app ⟨op T⟩).toFunctor.map e₂.hom.fst ≫ d₂.iso.hom)) := by
          simp only [Category.assoc]
      _ = c₁.iso.hom ≫ (eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj h) ≫
            (c₂.iso.hom ≫ (v.app ⟨op T⟩).toFunctor.map e₂.hom.snd)) := by
          rw [hw2]
      _ = (c₁.iso.hom ≫ eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj h) ≫ c₂.iso.hom) ≫
            (v.app ⟨op T⟩).toFunctor.map e₂.hom.snd := by
          simp only [Category.assoc]
  have hψcomp : ∀ {T : Scheme.{u}}
      {c₁ c₂ : Limits.CategoricalPullback (vP.app ⟨op T⟩).toFunctor (vP.app ⟨op T⟩).toFunctor}
      (hmid : c₁.snd = c₂.fst),
      ψobj ⟨c₁.fst, c₂.snd, c₁.iso ≪≫ eqToIso (congrArg (vP.app ⟨op T⟩).toFunctor.obj hmid) ≪≫
          c₂.iso⟩ ≅
        (⟨(ψobj c₁).fst, (ψobj c₂).snd, (ψobj c₁).iso ≪≫
          eqToIso (congrArg (v.app ⟨op T⟩).toFunctor.obj
            (congrArg (fun z => (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
              ⟨⟨pt (yoneda.obj P) z ≫ gP⟩⟩)) hmid)) ≪≫ (ψobj c₂).iso⟩ :
          Limits.CategoricalPullback (v.app ⟨op T⟩).toFunctor (v.app ⟨op T⟩).toFunctor) := by
    intro T c₁ c₂ hmid
    obtain ⟨a1, a2, φ1⟩ := c₁
    obtain ⟨b1, b2, φ2⟩ := c₂
    cases hmid
    refine Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
    simp [hψobj_iso, Category.assoc]
  have hψrestr : ∀ {X T : Scheme.{u}} (f : X ⟶ T)
      (c : Limits.CategoricalPullback (vP.app ⟨op T⟩).toFunctor (vP.app ⟨op T⟩).toFunctor),
      ψobj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} vP vP f.op).obj c) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v v f.op).obj (ψobj c) := by
    intro X T f c
    obtain ⟨a1, a2, φ⟩ := c
    refine Limits.CategoricalPullback.mkIso
      ⟨eqToHom (hobj_a f a1).symm, eqToHom (hobj_a f a1), (eqToHom_trans _ _).trans rfl,
        (eqToHom_trans _ _).trans rfl⟩
      ⟨eqToHom (hobj_a f a2).symm, eqToHom (hobj_a f a2), (eqToHom_trans _ _).trans rfl,
        (eqToHom_trans _ _).trans rfl⟩ ?_
    show (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a1).symm) ≫
        ((v.naturality f.op.toLoc).hom.toNatTrans.app
          (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
            ⟨⟨pt (yoneda.obj P) a1 ≫ gP⟩⟩) ≫
        (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          ((αobj a1).inv ≫ (g.app ⟨op T⟩).toFunctor.map φ.hom ≫ (αobj a2).hom) ≫
        (v.naturality f.op.toLoc).inv.toNatTrans.app
          (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
            ⟨⟨pt (yoneda.obj P) a2 ≫ gP⟩⟩)) =
      ((αobj (((schemeStack P).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a1)).inv ≫
        (g.app ⟨op X⟩).toFunctor.map
          ((vP.naturality f.op.toLoc).hom.toNatTrans.app a1 ≫
            (W'.toSchPseudofunctor.map f.op.toLoc).toFunctor.map φ.hom ≫
            (vP.naturality f.op.toLoc).inv.toNatTrans.app a2) ≫
        (αobj (((schemeStack P).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a2)).hom) ≫
      (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a2).symm)
    have hcancel_eq1 : ∀ {Z : (W.toSchPseudofunctor.obj ⟨op X⟩)}
        (w' : (v.app ⟨op X⟩).toFunctor.obj
            (((schemeStack V).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
                ⟨⟨pt (yoneda.obj P) a1 ≫ gP⟩⟩)) ⟶ Z),
        (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a1)) ≫
          (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a1).symm) ≫ w' = w' := by
      intro Z w'
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ w') (by
          rw [← CategoryTheory.Functor.map_comp, eqToHom_trans]
          show (v.app ⟨op X⟩).toFunctor.map (𝟙 _) = 𝟙 _
          exact CategoryTheory.Functor.map_id _ _))).trans (Category.id_comp _)
    have hcancel_eq2' : (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a2)) ≫
        (v.app ⟨op X⟩).toFunctor.map (eqToHom (hobj_a f a2).symm) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, eqToHom_trans]
      show (v.app ⟨op X⟩).toFunctor.map (𝟙 _) = 𝟙 _
      exact CategoryTheory.Functor.map_id _ _
    have hcancel_v : ∀ {Z : (W.toSchPseudofunctor.obj ⟨op X⟩)}
        (w' : (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            ((v.app ⟨op T⟩).toFunctor.obj
              (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
                ⟨⟨pt (yoneda.obj P) a1 ≫ gP⟩⟩)) ⟶ Z),
        (v.naturality f.op.toLoc).inv.toNatTrans.app
            (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
              ⟨⟨pt (yoneda.obj P) a1 ≫ gP⟩⟩) ≫
          (v.naturality f.op.toLoc).hom.toNatTrans.app
            (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
              ⟨⟨pt (yoneda.obj P) a1 ≫ gP⟩⟩) ≫ w' = w' := by
      intro Z w'
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ w') (Cat.Hom.inv_hom_id_toNatTrans_app (v.naturality f.op.toLoc) (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨pt (yoneda.obj P) a1 ≫ gP⟩⟩)))).trans
        (Category.id_comp _)
    have hcancel_α1 : ∀ {Z : (W.toSchPseudofunctor.obj ⟨op X⟩)}
        (w' : (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            ((g.app ⟨op T⟩).toFunctor.obj ((vP.app ⟨op T⟩).toFunctor.obj a1)) ⟶ Z),
        (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (αobj a1).hom ≫
          (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (αobj a1).inv ≫ w' = w' := by
      intro Z w'
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ w') (by
          rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
            CategoryTheory.Functor.map_id]))).trans (Category.id_comp _)
    have hcancel_vP : ∀ {Z : (W.toSchPseudofunctor.obj ⟨op X⟩)}
        (w' : (g.app ⟨op X⟩).toFunctor.obj
            ((W'.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              ((vP.app ⟨op T⟩).toFunctor.obj a2)) ⟶ Z),
        (g.app ⟨op X⟩).toFunctor.map ((vP.naturality f.op.toLoc).inv.toNatTrans.app a2) ≫
          (g.app ⟨op X⟩).toFunctor.map ((vP.naturality f.op.toLoc).hom.toNatTrans.app a2) ≫
            w' = w' := by
      intro Z w'
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ w') (by
          rw [← CategoryTheory.Functor.map_comp, Cat.Hom.inv_hom_id_toNatTrans_app]
          exact CategoryTheory.Functor.map_id _ _))).trans (Category.id_comp _)
    have hgnatφ' : ∀ {Z : (W.toSchPseudofunctor.obj ⟨op X⟩)}
        (w' : (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            ((g.app ⟨op T⟩).toFunctor.obj ((vP.app ⟨op T⟩).toFunctor.obj a2)) ⟶ Z),
        (g.app ⟨op X⟩).toFunctor.map
            ((W'.toSchPseudofunctor.map f.op.toLoc).toFunctor.map φ.hom) ≫
          (g.naturality f.op.toLoc).hom.toNatTrans.app ((vP.app ⟨op T⟩).toFunctor.obj a2) ≫
            w' =
        (g.naturality f.op.toLoc).hom.toNatTrans.app ((vP.app ⟨op T⟩).toFunctor.obj a1) ≫
          (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            ((g.app ⟨op T⟩).toFunctor.map φ.hom) ≫ w' := by
      intro Z w'
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ w') ((g.naturality f.op.toLoc).hom.toNatTrans.naturality φ.hom))).trans
        (Category.assoc _ _ _)
    have hcancel_αrP1 : ∀ {Z : (W.toSchPseudofunctor.obj ⟨op X⟩)}
        (w' : (g.app ⟨op X⟩).toFunctor.obj
            ((vP.app ⟨op X⟩).toFunctor.obj
              (((schemeStack P).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a1)) ⟶ Z),
        (αobj (((schemeStack P).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a1)).hom ≫
          (αobj (((schemeStack P).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a1)).inv ≫
            w' = w' := by
      intro Z w'
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ w') (Iso.hom_inv_id _))).trans (Category.id_comp _)
    apply (cancel_epi (αobj
      (((schemeStack P).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a1)).hom).mp
    trans (g.app ⟨op X⟩).toFunctor.map ((vP.naturality f.op.toLoc).hom.toNatTrans.app a1) ≫
      (g.naturality f.op.toLoc).hom.toNatTrans.app ((vP.app ⟨op T⟩).toFunctor.obj a1) ≫
      (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
        ((g.app ⟨op T⟩).toFunctor.map φ.hom) ≫
      (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (αobj a2).hom ≫
      (v.naturality f.op.toLoc).inv.toNatTrans.app
        (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
          ⟨⟨pt (yoneda.obj P) a2 ≫ gP⟩⟩)
    · rw [hαnat f a1]
      simp only [Category.assoc, hcancel_eq1, hcancel_v, hcancel_α1,
        CategoryTheory.Functor.map_comp, Category.comp_id]
    · rw [hαnat f a2]
      simp only [Category.assoc, hcancel_αrP1, CategoryTheory.Functor.map_comp,
        hcancel_vP, hgnatφ', hcancel_eq2', Category.comp_id]
      exact congrArg (fun w => ((g.app ⟨op X⟩).toFunctor.map ((vP.naturality f.op.toLoc).hom.toNatTrans.app a1) ≫ (g.naturality f.op.toLoc).hom.toNatTrans.app ((vP.app ⟨op T⟩).toFunctor.obj a1) ≫ (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((g.app ⟨op T⟩).toFunctor.map φ.hom) ≫ (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (αobj a2).hom ≫ w)) (Category.comp_id ((v.naturality f.op.toLoc).inv.toNatTrans.app ⟨⟨pt (yoneda.obj P) a2 ≫ gP⟩⟩)).symm
  let ψNat : RrepP.space ⟶ Rrep.space :=
    { app := fun T' => TypeCat.ofHom fun x => Rrep.pointOf (ψobj (RrepP.objOf x))
      naturality := by
        intro T' T'' w
        ext x
        change Rrep.pointOf (ψobj (RrepP.objOf (RrepP.space.map w x))) =
          Rrep.space.map w (Rrep.pointOf (ψobj (RrepP.objOf x)))
        rw [← Rrep.pointOf_restrict]
        apply Rrep.pointOf_eq_iff.mpr
        obtain ⟨e0⟩ : Nonempty (RrepP.objOf (RrepP.space.map w x) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} vP vP w).obj (RrepP.objOf x)) := by
          apply RrepP.pointOf_eq_iff.mp
          rw [RrepP.pointOf_objOf, RrepP.pointOf_restrict, RrepP.pointOf_objOf]
        exact ⟨(hψiso ⟨e0⟩).some ≪≫ (hψrestr w.unop (RrepP.objOf x))⟩ }
  let ψpre : yoneda.obj SP ⟶ yoneda.obj S := εP.hom ≫ ψNat ≫ ε.inv
  let ψ : SP ⟶ S := Yoneda.fullyFaithful.preimage ψpre
  have hψmap : yoneda.map ψ = ψpre := Yoneda.fullyFaithful.map_preimage ψpre
  have hψpt : ∀ {T : Scheme.{u}} (r : T ⟶ SP),
      ε.hom.app (op T) (r ≫ ψ) =
        Rrep.pointOf (ψobj (RrepP.objOf (εP.hom.app (op T) r))) := by
    intro T r
    have hEq : yoneda.map ψ ≫ ε.hom = εP.hom ≫ ψNat := by
      rw [hψmap]
      show (εP.hom ≫ ψNat ≫ ε.inv) ≫ ε.hom = εP.hom ≫ ψNat
      simp [Category.assoc]
    have h := congrArg (fun α : yoneda.obj SP ⟶ Rrep.space => α.app (op T) r) hEq
    exact h
  have hψobjOf : ∀ {T : Scheme.{u}} (r : T ⟶ SP),
      Rrep.objOf (ε.hom.app (op T) (r ≫ ψ)) ≅
        ψobj (RrepP.objOf (εP.hom.app (op T) r)) := by
    intro T r
    apply Nonempty.some
    apply Rrep.pointOf_eq_iff.mp
    rw [Rrep.pointOf_objOf, hψpt]
  have hψsource : ψ ≫ GA.source = GP.source ≫ gP := by
    apply yoneda.map_injective
    ext ⟨T⟩ r
    show (r ≫ ψ) ≫ GA.source = r ≫ GP.source ≫ gP
    calc (r ≫ ψ) ≫ GA.source
        = Rrep.toSource.app (op T) (ε.hom.app (op T) (r ≫ ψ)) := by
          have h := congrArg (fun α : yoneda.obj S ⟶ yoneda.obj V =>
            α.app (op T) (r ≫ ψ)) hsS
          simpa using h.symm
      _ = pt (yoneda.obj V) (ψobj (RrepP.objOf (εP.hom.app (op T) r))).fst := by
          rw [hψpt, htoSource_pointOfS]
      _ = pt (yoneda.obj P) (RrepP.objOf (εP.hom.app (op T) r)).fst ≫ gP := hpt_mk _
      _ = (r ≫ GP.source) ≫ gP := by rw [hpt_fstP]
      _ = r ≫ GP.source ≫ gP := Category.assoc _ _ _
  have hψtarget : ψ ≫ GA.target = GP.target ≫ gP := by
    apply yoneda.map_injective
    ext ⟨T⟩ r
    show (r ≫ ψ) ≫ GA.target = r ≫ GP.target ≫ gP
    calc (r ≫ ψ) ≫ GA.target
        = Rrep.toBase.app (op T) (ε.hom.app (op T) (r ≫ ψ)) := by
          have h := congrArg (fun α : yoneda.obj S ⟶ yoneda.obj V =>
            α.app (op T) (r ≫ ψ)) htS
          simpa using h.symm
      _ = pt (yoneda.obj V) (ψobj (RrepP.objOf (εP.hom.app (op T) r))).snd := by
          rw [hψpt, htoBase_pointOfS]
      _ = pt (yoneda.obj P) (RrepP.objOf (εP.hom.app (op T) r)).snd ≫ gP := hpt_mk _
      _ = (r ≫ GP.target) ≫ gP := by rw [hpt_sndP]
      _ = r ≫ GP.target ≫ gP := Category.assoc _ _ _
  have hψunit : GP.unit ≫ ψ = gP ≫ GA.unit := by
    apply yoneda.map_injective
    ext ⟨T⟩ m
    show (m ≫ GP.unit) ≫ ψ = (m ≫ gP) ≫ GA.unit
    apply hinjS
    rw [hψpt, hmatchP.unit_match, hmatchS.unit_match]
    apply Rrep.pointOf_eq_iff.mpr
    refine ⟨(hψiso (RrepP.pointOf_eq_iff.mp (RrepP.pointOf_objOf _))).some ≪≫ ?_⟩
    refine Limits.CategoricalPullback.mkIso
      (eqToIso (pt_injective (show pt (yoneda.obj V)
          (ψobj (⟨⟨⟨m⟩⟩, ⟨⟨m⟩⟩, Iso.refl _⟩ :
            Limits.CategoricalPullback (vP.app ⟨op T⟩).toFunctor
              (vP.app ⟨op T⟩).toFunctor)).fst =
            pt (yoneda.obj V) (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
              ⟨⟨m ≫ gP⟩⟩) from by
            show pt (yoneda.obj P)
                (⟨⟨⟨m⟩⟩, ⟨⟨m⟩⟩, Iso.refl _⟩ :
                  Limits.CategoricalPullback (vP.app ⟨op T⟩).toFunctor
                    (vP.app ⟨op T⟩).toFunctor).fst ≫ gP = m ≫ gP
            rw [hpt_mk])))
      (eqToIso (pt_injective (show pt (yoneda.obj V)
          (ψobj (⟨⟨⟨m⟩⟩, ⟨⟨m⟩⟩, Iso.refl _⟩ :
            Limits.CategoricalPullback (vP.app ⟨op T⟩).toFunctor
              (vP.app ⟨op T⟩).toFunctor)).snd =
            pt (yoneda.obj V) (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
              ⟨⟨m ≫ gP⟩⟩) from by
            show pt (yoneda.obj P)
                (⟨⟨⟨m⟩⟩, ⟨⟨m⟩⟩, Iso.refl _⟩ :
                  Limits.CategoricalPullback (vP.app ⟨op T⟩).toFunctor
                    (vP.app ⟨op T⟩).toFunctor).snd ≫ gP = m ≫ gP
            rw [hpt_mk]))) ?_
    show (v.app ⟨op T⟩).toFunctor.map _ ≫ (Iso.refl _).hom =
      (ψobj (⟨⟨⟨m⟩⟩, ⟨⟨m⟩⟩, Iso.refl _⟩ :
        Limits.CategoricalPullback (vP.app ⟨op T⟩).toFunctor
          (vP.app ⟨op T⟩).toFunctor)).iso.hom ≫ (v.app ⟨op T⟩).toFunctor.map _
    rw [hψobj_iso]
    simp [Category.assoc]
    rw [Category.id_comp]
  have hψinv : ∀ {T : Scheme.{u}} (r : T ⟶ SP),
      r ≫ GP.inverse ≫ ψ = r ≫ ψ ≫ GA.inverse := by
    intro T r
    apply hinjS
    have hL : ε.hom.app (op T) (r ≫ GP.inverse ≫ ψ) =
        Rrep.pointOf (ψobj (RrepP.objOf (εP.hom.app (op T) (r ≫ GP.inverse)))) := by
      rw [← Category.assoc]
      exact hψpt _
    have hR : ε.hom.app (op T) (r ≫ ψ ≫ GA.inverse) =
        Rrep.pointOf ⟨(Rrep.objOf (ε.hom.app (op T) (r ≫ ψ))).snd,
          (Rrep.objOf (ε.hom.app (op T) (r ≫ ψ))).fst,
          (Rrep.objOf (ε.hom.app (op T) (r ≫ ψ))).iso.symm⟩ := by
      rw [← Category.assoc]
      exact hmatchS.inverse_match _
    rw [hL, hR]
    apply Rrep.pointOf_eq_iff.mpr
    have e1 : RrepP.objOf (εP.hom.app (op T) (r ≫ GP.inverse)) ≅
        ⟨(RrepP.objOf (εP.hom.app (op T) r)).snd, (RrepP.objOf (εP.hom.app (op T) r)).fst,
          (RrepP.objOf (εP.hom.app (op T) r)).iso.symm⟩ := by
      apply Nonempty.some
      apply RrepP.pointOf_eq_iff.mp
      rw [RrepP.pointOf_objOf, hmatchP.inverse_match]
    exact ⟨(hψiso ⟨e1⟩).some ≪≫ (hψswap _) ≪≫ (hswapIsoV (hψobjOf r)).symm⟩
  have hmidOfP : ∀ {T : Scheme.{u}} {p q : T ⟶ SP} (h : p ≫ GP.target = q ≫ GP.source),
      (RrepP.objOf (εP.hom.app (op T) p)).snd = (RrepP.objOf (εP.hom.app (op T) q)).fst := by
    intro T p q h
    apply pt_injective
    rw [hpt_sndP, hpt_fstP, h]
  have hmidOfS : ∀ {T : Scheme.{u}} {p q : T ⟶ SP}
      (h : (p ≫ ψ) ≫ GA.target = (q ≫ ψ) ≫ GA.source),
      (Rrep.objOf (ε.hom.app (op T) (p ≫ ψ))).snd =
        (Rrep.objOf (ε.hom.app (op T) (q ≫ ψ))).fst := by
    intro T p q h
    apply pt_injective
    rw [hpt_sndS, hpt_fstS, h]
  have hψcomp' : ∀ {T : Scheme.{u}} (p q : T ⟶ SP) (h : p ≫ GP.target = q ≫ GP.source)
      (h' : p ≫ ψ ≫ GA.target = q ≫ ψ ≫ GA.source),
      (Limits.pullback.lift p q h ≫ GP.composition) ≫ ψ =
        Limits.pullback.lift (p ≫ ψ) (q ≫ ψ) h' ≫ GA.composition := by
    intro T p q h h'
    have h'' : (p ≫ ψ) ≫ GA.target = (q ≫ ψ) ≫ GA.source := by
      rw [Category.assoc, Category.assoc]
      exact h'
    apply hinjS
    rw [hψpt, hmatchP.composition_match p q h (hmidOfP h),
      hmatchS.composition_match (p ≫ ψ) (q ≫ ψ) h'' (hmidOfS h'')]
    apply Rrep.pointOf_eq_iff.mpr
    refine ⟨(hψiso (RrepP.pointOf_eq_iff.mp (RrepP.pointOf_objOf _))).some ≪≫
      (hψcomp (hmidOfP h)) ≪≫ ?_⟩
    exact (hcompIsoV (hmidOfS h'')
      (congrArg (fun z => (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
        ⟨⟨pt (yoneda.obj P) z ≫ gP⟩⟩)) (hmidOfP h))
      (hψobjOf p) (hψobjOf q)).symm
  exact ⟨ψ, hψsource, hψtarget, hψunit, hψinv, hψcomp', hψpt⟩

end HodgeAtoms.Stack
