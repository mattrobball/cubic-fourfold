module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving.api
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

/-- The source square of the arrow map `ψ` over `gP` is cartesian: given `ψ`
constructed from the representation `R`, the comparison `e` and the modification `μ`
(with pointwise formula `hψpt` through `αobj`/`ψobj` as in the psi construction) and
given that `g` is stabilizer-preserving so the induced map on arrow endpoints is
injective on stabilizers, the source square is a pullback in schemes. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_groupoid_hom_arrow_pullback_package_source_pullback"]
theorem wellNighAffine_coarseInduced_etale_groupoidHom_arrowPullbackPackage_sourcePullback
    (W' W : StackInGroupoids.{u}) (V P : Scheme.{u})
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (vP : StackInGroupoids.Hom (schemeStack P) W')
    (g : StackInGroupoids.Hom W' W) (gP : P ⟶ V)
    (hg_stab : IsStabilizerPreserving g)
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
    ∀ (ψ : SP ⟶ S), ψ ≫ GA.source = GP.source ≫ gP →
      (∀ {T : Scheme.{u}} (r : T ⟶ SP),
        ε.hom.app (op T) (r ≫ ψ) =
          Rrep.pointOf (ψobj (RrepP.objOf (εP.hom.app (op T) r)))) →
      IsPullback ψ GP.source GA.source gP := by
  intro αobj0 ψobj0 ψ hψsource hψpt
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
  have heinj : ∀ {T : Scheme.{u}} {x y : T ⟶ P},
      e.hom.app (op T) x = e.hom.app (op T) y → x = y := by
    intro T x y h
    have h2 := congrArg (e.inv.app (op T)) h
    rwa [he_inv_hom, he_inv_hom] at h2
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
  have hmapEqToHom : ∀ {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D]
      (F : C ⥤ D) {x y : C} (p : x = y), F.map (eqToHom p) = eqToHom (congrArg F.obj p) := by
    intro C _ D _ F x y p
    cases p
    simp
  have heqcan : ∀ {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D]
      (F : C ⥤ D) {x y : C} (h : x = y),
      eqToHom (congrArg F.obj h) ≫ eqToHom (congrArg F.obj h.symm) = 𝟙 _ := by
    intro C _ D _ F x y h
    cases h
    simp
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
  have hαR : ∀ {T : Scheme.{u}} (a : (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩),
      Nonempty ((⟨(vP.app ⟨op T⟩).toFunctor.obj a,
          (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
            ⟨⟨pt (yoneda.obj P) a ≫ gP⟩⟩), αobj a⟩ :
        Limits.CategoricalPullback (g.app ⟨op T⟩).toFunctor (v.app ⟨op T⟩).toFunctor) ≅
        R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))) := by
    intro T a
    haveI := W'.isGroupoid T
    haveI : IsIso ((μ.app ⟨op T⟩).toNatTrans.app a) :=
      CategoryTheory.IsGroupoid.all_isIso _
    refine ⟨Limits.CategoricalPullback.mkIso
      ((asIso ((μ.app ⟨op T⟩).toNatTrans.app a)).symm ≪≫ eqToIso (hμcomp_dom a))
      (eqToIso (hR_snd_eq (pt (yoneda.obj P) a)).symm) ?_⟩
    have hfst : ((asIso ((μ.app ⟨op T⟩).toNatTrans.app a)).symm ≪≫
        eqToIso (hμcomp_dom a)).hom =
        CategoryTheory.inv ((μ.app ⟨op T⟩).toNatTrans.app a) ≫ eqToHom (hμcomp_dom a) := by
      simp [Category.assoc]
    have hsnd : (v.app ⟨op T⟩).toFunctor.map
        (eqToIso (hR_snd_eq (pt (yoneda.obj P) a)).symm).hom =
        eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
          (hR_snd_eq (pt (yoneda.obj P) a)).symm) := by
      rw [show (eqToIso (hR_snd_eq (pt (yoneda.obj P) a)).symm).hom =
        eqToHom (hR_snd_eq (pt (yoneda.obj P) a)).symm from rfl]
      exact hmapEqToHom _ _
    have h1 : eqToHom (congrArg (g.app ⟨op T⟩).toFunctor.obj (hμcomp_dom a)) = 𝟙 _ := rfl
    apply (cancel_epi ((g.app ⟨op T⟩).toFunctor.map ((μ.app ⟨op T⟩).toNatTrans.app a))).mp
    rw [hfst, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
    simp only [← Category.assoc, IsIso.hom_inv_id, Category.id_comp, hmapEqToHom, h1,
      Category.comp_id]
    have heq2 : ((R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).iso.hom ≫
        eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
          (hR_snd_eq (pt (yoneda.obj P) a)))) ≫
        eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
          (hR_snd_eq (pt (yoneda.obj P) a)).symm) =
        (R.objOf (e.hom.app (op T) (pt (yoneda.obj P) a))).iso.hom := by
      rw [Category.assoc, heqcan (v.app ⟨op T⟩).toFunctor (hR_snd_eq (pt (yoneda.obj P) a)),
        Category.comp_id]
    rw [hαeq' a, hsnd]
    exact (Category.id_comp _).trans heq2.symm
  let ψobj : ∀ {T : Scheme.{u}}
      (c : Limits.CategoricalPullback (vP.app ⟨op T⟩).toFunctor (vP.app ⟨op T⟩).toFunctor),
      Limits.CategoricalPullback (v.app ⟨op T⟩).toFunctor (v.app ⟨op T⟩).toFunctor :=
    fun {T} c => ⟨(show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
        ⟨⟨pt (yoneda.obj P) c.fst ≫ gP⟩⟩),
      (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
        ⟨⟨pt (yoneda.obj P) c.snd ≫ gP⟩⟩),
      (αobj c.fst).symm ≪≫ (g.app ⟨op T⟩).toFunctor.mapIso c.iso ≪≫ αobj c.snd⟩
  have hψpt' : ∀ {T : Scheme.{u}} (r : T ⟶ SP),
      ε.hom.app (op T) (r ≫ ψ) =
        Rrep.pointOf (ψobj (RrepP.objOf (εP.hom.app (op T) r))) := hψpt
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
  have heqIsoHom : ∀ {C : Type (u + 1)} [Category.{u} C] {x y : C} (h : x = y),
      (eqToIso h).hom = eqToHom h := by
    intro C _ x y h
    cases h
    rfl
  have hEqTrans : ∀ {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D]
      (F : C ⥤ D) {x y z : C} (h1 : x = y) (h2 : y = z),
      eqToHom (congrArg F.obj h1) ≫ eqToHom (congrArg F.obj h2) =
        eqToHom (congrArg F.obj (h1.trans h2)) := by
    intro C _ D _ F x y z h1 h2
    cases h1
    cases h2
    simp
  have hsrcPull : ∀ {T : Scheme.{u}} (sArr : T ⟶ S) (p1 : T ⟶ P)
      (h : sArr ≫ GA.source = p1 ≫ gP),
      ∃! r : T ⟶ SP, r ≫ ψ = sArr ∧ r ≫ GP.source = p1 := by
    intro T sArr p1 h
    let aObj : (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨p1⟩⟩
    have haObjpt : pt (yoneda.obj P) aObj = p1 := hpt_mk p1
    let cS : Limits.CategoricalPullback (v.app ⟨op T⟩).toFunctor (v.app ⟨op T⟩).toFunctor :=
      Rrep.objOf (ε.hom.app (op T) sArr)
    have hfstEq : cS.fst =
        (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨p1 ≫ gP⟩⟩) := by
      apply pt_injective
      show pt (yoneda.obj V) (Rrep.objOf (ε.hom.app (op T) sArr)).fst =
        pt (yoneda.obj V) (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
          ⟨⟨p1 ≫ gP⟩⟩)
      rw [hpt_fstS, hpt_mk]
      exact h
    have hsndEq : cS.snd =
        (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
          ⟨⟨sArr ≫ GA.target⟩⟩) := by
      apply pt_injective
      show pt (yoneda.obj V) (Rrep.objOf (ε.hom.app (op T) sArr)).snd =
        pt (yoneda.obj V) (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
          ⟨⟨sArr ≫ GA.target⟩⟩)
      rw [hpt_sndS, hpt_mk]
    have hptEq : (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
        ⟨⟨pt (yoneda.obj P) aObj ≫ gP⟩⟩) =
        (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨p1 ≫ gP⟩⟩) :=
      congrArg (fun m => (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
        ⟨⟨m ≫ gP⟩⟩)) haObjpt
    let αa' : (g.app ⟨op T⟩).toFunctor.obj ((vP.app ⟨op T⟩).toFunctor.obj aObj) ≅
        (v.app ⟨op T⟩).toFunctor.obj
          (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨p1 ≫ gP⟩⟩) :=
      αobj aObj ≪≫ eqToIso (congrArg (v.app ⟨op T⟩).toFunctor.obj hptEq)
    let sIso : (v.app ⟨op T⟩).toFunctor.obj
        (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨p1 ≫ gP⟩⟩) ≅
        (v.app ⟨op T⟩).toFunctor.obj
          (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
            ⟨⟨sArr ≫ GA.target⟩⟩) :=
      eqToIso (congrArg (v.app ⟨op T⟩).toFunctor.obj hfstEq.symm) ≪≫ cS.iso ≪≫
        eqToIso (congrArg (v.app ⟨op T⟩).toFunctor.obj hsndEq)
    have hsIsoHom : sIso.hom =
        eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hfstEq.symm) ≫ cS.iso.hom ≫
          eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hsndEq) := by
      show (eqToIso (congrArg (v.app ⟨op T⟩).toFunctor.obj hfstEq.symm) ≪≫ cS.iso ≪≫
        eqToIso (congrArg (v.app ⟨op T⟩).toFunctor.obj hsndEq)).hom = _
      simp only [Iso.trans_hom, heqIsoHom]
    let tripleU : Limits.CategoricalPullback (g.app ⟨op T⟩).toFunctor
        (v.app ⟨op T⟩).toFunctor :=
      ⟨(vP.app ⟨op T⟩).toFunctor.obj aObj,
        (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
          ⟨⟨sArr ≫ GA.target⟩⟩), αa' ≪≫ sIso⟩
    let cMap : T ⟶ P := e.inv.app (op T) (R.pointOf tripleU)
    have hcEq : e.hom.app (op T) cMap = R.pointOf tripleU := he_hom_inv _
    have hcgb : cMap ≫ gP = sArr ≫ GA.target := by
      have h1 : R.toBase.app (op T) (e.hom.app (op T) cMap) = cMap ≫ gP := by
        have hh := congrArg (fun α : yoneda.obj P ⟶ yoneda.obj V =>
          α.app (op T) cMap) heP
        simpa using hh
      rw [hcEq, htoBase_pointOfR] at h1
      have h2 : pt (yoneda.obj V) tripleU.snd = sArr ≫ GA.target := hpt_mk _
      exact (h2.symm.trans h1).symm
    let cObj : (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨cMap⟩⟩
    have hcObjpt : pt (yoneda.obj P) cObj = cMap := hpt_mk cMap
    have hsndEqUC : (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
        ⟨⟨sArr ≫ GA.target⟩⟩) =
        (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
          ⟨⟨pt (yoneda.obj P) cObj ≫ gP⟩⟩) := by
      apply pt_injective
      rw [hpt_mk, hpt_mk, hcObjpt]
      exact hcgb.symm
    have isoObjU : R.objOf (e.hom.app (op T) cMap) ≅ tripleU := by
      apply (R.pointOf_eq_iff.mp ?_).some
      rw [R.pointOf_objOf]
      exact hcEq
    have isoUC : tripleU ≅ (⟨(vP.app ⟨op T⟩).toFunctor.obj cObj,
        (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
          ⟨⟨pt (yoneda.obj P) cObj ≫ gP⟩⟩), αobj cObj⟩ :
        Limits.CategoricalPullback (g.app ⟨op T⟩).toFunctor (v.app ⟨op T⟩).toFunctor) :=
      isoObjU.symm ≪≫
        eqToIso (congrArg R.objOf (congrArg (e.hom.app (op T)) hcObjpt.symm)) ≪≫
        (hαR cObj).some.symm
    let φiso : (vP.app ⟨op T⟩).toFunctor.obj aObj ≅
        (vP.app ⟨op T⟩).toFunctor.obj cObj :=
      (Limits.CategoricalPullback.π₁ _ _).mapIso isoUC
    have hφhomF : φiso.hom = isoUC.hom.fst := rfl
    have hsndUCeq : isoUC.hom.snd = eqToHom hsndEqUC := hsub _ _
    have hwUC2 : (g.app ⟨op T⟩).toFunctor.map φiso.hom ≫ (αobj cObj).hom =
        (αobj aObj).hom ≫
          eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hptEq) ≫ sIso.hom ≫
          eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hsndEqUC) := by
      have hw := isoUC.hom.w
      rw [← hφhomF, hsndUCeq, hmapEqToHom] at hw
      have hw2 : (g.app ⟨op T⟩).toFunctor.map φiso.hom ≫ (αobj cObj).hom =
          (((αobj aObj).hom ≫
            eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hptEq)) ≫ sIso.hom) ≫
            eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hsndEqUC) := hw
      rw [hw2]
      simp only [Category.assoc]
    let cP' : Limits.CategoricalPullback (vP.app ⟨op T⟩).toFunctor
        (vP.app ⟨op T⟩).toFunctor := ⟨aObj, cObj, φiso⟩
    have hfstEqψ : (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
        ⟨⟨pt (yoneda.obj P) aObj ≫ gP⟩⟩) = cS.fst := by
      apply pt_injective
      show pt (yoneda.obj V) (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
          ⟨⟨pt (yoneda.obj P) aObj ≫ gP⟩⟩) =
        pt (yoneda.obj V) (Rrep.objOf (ε.hom.app (op T) sArr)).fst
      rw [hpt_mk, hpt_fstS, haObjpt]
      exact h.symm
    have hsndEqψ : (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
        ⟨⟨pt (yoneda.obj P) cObj ≫ gP⟩⟩) = cS.snd := by
      apply pt_injective
      show pt (yoneda.obj V) (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
          ⟨⟨pt (yoneda.obj P) cObj ≫ gP⟩⟩) =
        pt (yoneda.obj V) (Rrep.objOf (ε.hom.app (op T) sArr)).snd
      rw [hpt_mk, hpt_sndS, hcObjpt]
      exact hcgb
    have heqHead : eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hptEq) ≫
        eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hfstEq.symm) =
        eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hfstEqψ) := by
      exact (hEqTrans (v.app ⟨op T⟩).toFunctor hptEq hfstEq.symm).trans
        (congrArg (fun p => eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj p))
          (show hptEq.trans hfstEq.symm = hfstEqψ from Subsingleton.elim _ _))
    have heqTrail : eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hsndEq) ≫
        eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hsndEqUC) ≫
        eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hsndEqψ) = 𝟙 _ := by
      exact ((congrArg
        (fun w => eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hsndEq) ≫ w)
        (hEqTrans (v.app ⟨op T⟩).toFunctor hsndEqUC hsndEqψ)).trans
        (hEqTrans (v.app ⟨op T⟩).toFunctor hsndEq (hsndEqUC.trans hsndEqψ))).trans
        (congrArg (fun p => eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj p))
          (show hsndEq.trans (hsndEqUC.trans hsndEqψ) =
            (show cS.snd = cS.snd from rfl) from Subsingleton.elim _ _))
    have hcP'fst : cP'.fst = aObj := rfl
    have hcP'snd : cP'.snd = cObj := rfl
    have hcP'iso : cP'.iso = φiso := rfl
    have hψhom : (ψobj cP').iso.hom =
        (αobj aObj).inv ≫ ((g.app ⟨op T⟩).toFunctor.map φiso.hom ≫ (αobj cObj).hom) := by
      rw [hψobj_iso]
      show (((αobj aObj).symm ≪≫ (g.app ⟨op T⟩).toFunctor.mapIso φiso ≪≫
          αobj cObj).hom) =
        (αobj aObj).inv ≫ ((g.app ⟨op T⟩).toFunctor.map φiso.hom ≫ (αobj cObj).hom)
      simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
        Category.assoc]
    have isoΨcP' : ψobj cP' ≅ cS := by
      refine Limits.CategoricalPullback.mkIso (eqToIso hfstEqψ) (eqToIso hsndEqψ) ?_
      rw [heqIsoHom, heqIsoHom, hmapEqToHom, hmapEqToHom]
      have hRHS : (ψobj cP').iso.hom ≫
          eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hsndEqψ) =
          eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hfstEqψ) ≫ cS.iso.hom := by
        rw [hψhom, hwUC2, hsIsoHom]
        simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp, heqHead]
        simp only [Category.assoc, heqTrail, Category.comp_id]
      exact hRHS.symm
    let r : T ⟶ SP := εP.inv.app (op T) (RrepP.pointOf cP')
    have hrεP : εP.hom.app (op T) r = RrepP.pointOf cP' := hεP_hom_inv _
    have hrψ : r ≫ ψ = sArr := by
      apply hinjS
      rw [hψpt' r, hrεP]
      have hεs : ε.hom.app (op T) sArr = Rrep.pointOf cS :=
        (Rrep.pointOf_objOf _).symm
      rw [hεs]
      apply Rrep.pointOf_eq_iff.mpr
      have e0 : RrepP.objOf (RrepP.pointOf cP') ≅ cP' := by
        apply (RrepP.pointOf_eq_iff.mp ?_).some
        rw [RrepP.pointOf_objOf]
      exact ⟨(hψiso ⟨e0⟩).some ≪≫ isoΨcP'⟩
    have hrsrc : r ≫ GP.source = p1 := by
      rw [← hpt_fstP r, hrεP]
      have e0 : RrepP.objOf (RrepP.pointOf cP') ≅ cP' := by
        apply (RrepP.pointOf_eq_iff.mp ?_).some
        rw [RrepP.pointOf_objOf]
      obtain ⟨e0⟩ := (RrepP.pointOf_eq_iff.mp (show
        RrepP.pointOf (RrepP.objOf (RrepP.pointOf cP')) = RrepP.pointOf cP' from
        RrepP.pointOf_objOf _))
      have hptfst : pt (yoneda.obj P) (RrepP.objOf (RrepP.pointOf cP')).fst =
          pt (yoneda.obj P) cP'.fst :=
        Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj P) e0.hom.fst
      rw [hptfst]
      exact haObjpt
    refine ⟨r, ⟨hrψ, hrsrc⟩, ?_⟩
    intro r' hr'
    let cP'' : Limits.CategoricalPullback (vP.app ⟨op T⟩).toFunctor
        (vP.app ⟨op T⟩).toFunctor :=
      RrepP.objOf (εP.hom.app (op T) r')
    have hfstEq' : cP''.fst = aObj := by
      apply pt_injective
      show pt (yoneda.obj P) (RrepP.objOf (εP.hom.app (op T) r')).fst =
        pt (yoneda.obj P) aObj
      rw [hpt_fstP, haObjpt]
      exact hr'.2
    let cMap' : T ⟶ P := r' ≫ GP.target
    let c'Obj : (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨cMap'⟩⟩
    have hcMap'pt : pt (yoneda.obj P) c'Obj = cMap' := hpt_mk cMap'
    have hsndEq' : cP''.snd = c'Obj := by
      apply pt_injective
      show pt (yoneda.obj P) (RrepP.objOf (εP.hom.app (op T) r')).snd =
        pt (yoneda.obj P) c'Obj
      rw [hpt_sndP, hcMap'pt]
    let φ' : (vP.app ⟨op T⟩).toFunctor.obj aObj ≅
        (vP.app ⟨op T⟩).toFunctor.obj c'Obj :=
      eqToIso (congrArg (vP.app ⟨op T⟩).toFunctor.obj hfstEq'.symm) ≪≫
        asIso cP''.iso.hom ≪≫
        eqToIso (congrArg (vP.app ⟨op T⟩).toFunctor.obj hsndEq')
    have hφ'hom : φ'.hom =
        eqToHom (congrArg (vP.app ⟨op T⟩).toFunctor.obj hfstEq'.symm) ≫
          cP''.iso.hom ≫
          eqToHom (congrArg (vP.app ⟨op T⟩).toFunctor.obj hsndEq') := by
      show (eqToIso (congrArg (vP.app ⟨op T⟩).toFunctor.obj hfstEq'.symm) ≪≫
        asIso cP''.iso.hom ≪≫
        eqToIso (congrArg (vP.app ⟨op T⟩).toFunctor.obj hsndEq')).hom = _
      simp only [Iso.trans_hom, heqIsoHom, asIso_hom]
    let cP''t : Limits.CategoricalPullback (vP.app ⟨op T⟩).toFunctor
        (vP.app ⟨op T⟩).toFunctor := ⟨aObj, c'Obj, φ'⟩
    have hisoct : cP''t ≅ cP'' := by
      refine Limits.CategoricalPullback.mkIso (eqToIso hfstEq'.symm)
        (eqToIso hsndEq'.symm) ?_
      rw [heqIsoHom, heqIsoHom, hmapEqToHom, hmapEqToHom]
      show eqToHom (congrArg (vP.app ⟨op T⟩).toFunctor.obj hfstEq'.symm) ≫
          cP''.iso.hom =
        φ'.hom ≫ eqToHom (congrArg (vP.app ⟨op T⟩).toFunctor.obj hsndEq'.symm)
      rw [hφ'hom, Category.assoc, Category.assoc,
        heqcan (vP.app ⟨op T⟩).toFunctor hsndEq']
      simp only [Category.comp_id]
    have hisoΨ2 : ψobj cP''t ≅ cS := by
      have hiso2 : ψobj cP'' ≅ cS := by
        apply (Rrep.pointOf_eq_iff.mp ?_).some
        show Rrep.pointOf (ψobj (RrepP.objOf (εP.hom.app (op T) r'))) =
          Rrep.pointOf cS
        rw [← hψpt' r', hr'.1]
        exact (Rrep.pointOf_objOf _).symm
      exact (hψiso ⟨hisoct⟩).some ≪≫ hiso2
    have hsndEqψ' : (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
        ⟨⟨pt (yoneda.obj P) c'Obj ≫ gP⟩⟩) = cS.snd :=
      pt_injective (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V)
        hisoΨ2.hom.snd)
    have hcMap'gb : cMap' ≫ gP = sArr ≫ GA.target := by
      have hh : pt (yoneda.obj V)
          (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
            ⟨⟨cMap' ≫ gP⟩⟩) = sArr ≫ GA.target := by
        rw [hpt_mk]
        have hh2 := congrArg (pt (yoneda.obj V)) hsndEqψ'
        rw [hpt_mk, hcMap'pt] at hh2
        rw [hh2]
        exact hpt_sndS sArr
      rwa [hpt_mk] at hh
    have hptEq2 : (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
        ⟨⟨cMap' ≫ gP⟩⟩) =
        (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
          ⟨⟨pt (yoneda.obj P) c'Obj ≫ gP⟩⟩) :=
      congrArg (fun m => (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
        ⟨⟨m ≫ gP⟩⟩)) hcMap'pt.symm
    let sIso' : (v.app ⟨op T⟩).toFunctor.obj
        (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨p1 ≫ gP⟩⟩) ≅
        (v.app ⟨op T⟩).toFunctor.obj
          (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
            ⟨⟨cMap' ≫ gP⟩⟩) :=
      eqToIso (congrArg (v.app ⟨op T⟩).toFunctor.obj hfstEq.symm) ≪≫ cS.iso ≪≫
        eqToIso (congrArg (v.app ⟨op T⟩).toFunctor.obj
          (hptEq2.trans hsndEqψ').symm)
    have hsIso'Hom : sIso'.hom =
        eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hfstEq.symm) ≫ cS.iso.hom ≫
          eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
            (hptEq2.trans hsndEqψ').symm) := by
      show (eqToIso (congrArg (v.app ⟨op T⟩).toFunctor.obj hfstEq.symm) ≪≫ cS.iso ≪≫
        eqToIso (congrArg (v.app ⟨op T⟩).toFunctor.obj
          (hptEq2.trans hsndEqψ').symm)).hom = _
      simp only [Iso.trans_hom, heqIsoHom]
    have htrail2 : eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
        (hptEq2.trans hsndEqψ').symm) ≫
        eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hptEq2) ≫
        eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hsndEqψ') = 𝟙 _ := by
      exact ((congrArg
        (fun w => eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
          (hptEq2.trans hsndEqψ').symm) ≫ w)
        (hEqTrans (v.app ⟨op T⟩).toFunctor hptEq2 hsndEqψ')).trans
        (hEqTrans (v.app ⟨op T⟩).toFunctor (hptEq2.trans hsndEqψ').symm
          (hptEq2.trans hsndEqψ'))).trans
        (congrArg (fun p => eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj p))
          (show ((hptEq2.trans hsndEqψ').symm).trans (hptEq2.trans hsndEqψ') =
            (show cS.snd = cS.snd from rfl) from Subsingleton.elim _ _))
    have hfstΨ2eq : hisoΨ2.hom.fst = eqToHom hfstEqψ := hsub _ _
    have hsndΨ2eq : hisoΨ2.hom.snd = eqToHom hsndEqψ' := hsub _ _
    have hψisoT : (ψobj cP''t).iso.hom =
        eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hptEq) ≫ sIso'.hom ≫
          eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hptEq2) := by
      apply (cancel_mono (eqToIso (congrArg (v.app ⟨op T⟩).toFunctor.obj
        hsndEqψ')).hom).mp
      rw [heqIsoHom, hsIso'Hom]
      have hw2'' : eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hfstEqψ) ≫
          cS.iso.hom =
          (ψobj cP''t).iso.hom ≫
            eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hsndEqψ') := by
        have hw := hisoΨ2.hom.w
        rw [hfstΨ2eq, hsndΨ2eq, hmapEqToHom, hmapEqToHom] at hw
        exact hw
      rw [← hw2'']
      simp only [← Category.assoc, heqHead]
      simp only [Category.assoc, htrail2, Category.comp_id]
    have hψhom2 : (ψobj cP''t).iso.hom =
        (αobj aObj).inv ≫ ((g.app ⟨op T⟩).toFunctor.map φ'.hom ≫
          (αobj c'Obj).hom) := by
      rw [hψobj_iso]
      show (((αobj aObj).symm ≪≫ (g.app ⟨op T⟩).toFunctor.mapIso φ' ≪≫
          αobj c'Obj).hom) =
        (αobj aObj).inv ≫ ((g.app ⟨op T⟩).toFunctor.map φ'.hom ≫ (αobj c'Obj).hom)
      simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
        Category.assoc]
    have hkey : (g.app ⟨op T⟩).toFunctor.map φ'.hom ≫ (αobj c'Obj).hom =
        (αobj aObj).hom ≫
          eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hptEq) ≫ sIso'.hom ≫
          eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hptEq2) := by
      have hh := congrArg (fun w => (αobj aObj).hom ≫ w) (hψhom2.symm.trans hψisoT)
      simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] at hh
      simp only [Category.assoc] at hh
      exact hh
    let tripleU' : Limits.CategoricalPullback (g.app ⟨op T⟩).toFunctor
        (v.app ⟨op T⟩).toFunctor :=
      ⟨(vP.app ⟨op T⟩).toFunctor.obj aObj,
        (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨cMap' ≫ gP⟩⟩),
        αa' ≪≫ sIso'⟩
    have hsndEqC' : (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
        ⟨⟨cMap' ≫ gP⟩⟩) =
        (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
          ⟨⟨sArr ≫ GA.target⟩⟩) := by
      apply pt_injective
      rw [hpt_mk, hpt_mk]
      exact hcMap'gb
    have htiso' : tripleU'.iso.hom =
        ((αobj aObj).hom ≫ eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hptEq)) ≫
          sIso'.hom := rfl
    have htiso : tripleU.iso.hom =
        ((αobj aObj).hom ≫ eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hptEq)) ≫
          sIso.hom := rfl
    have isoU'chosen : tripleU' ≅ (⟨(vP.app ⟨op T⟩).toFunctor.obj c'Obj,
        (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
          ⟨⟨pt (yoneda.obj P) c'Obj ≫ gP⟩⟩), αobj c'Obj⟩ :
        Limits.CategoricalPullback (g.app ⟨op T⟩).toFunctor (v.app ⟨op T⟩).toFunctor) := by
      refine Limits.CategoricalPullback.mkIso φ' (eqToIso hptEq2) ?_
      rw [htiso', heqIsoHom, hmapEqToHom, hkey]
      simp only [Category.assoc]
    have hsIsoEq : sIso.hom = sIso'.hom ≫
        eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hsndEqC') := by
      rw [hsIsoHom, hsIso'Hom]
      have htrail3 : eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
          (hptEq2.trans hsndEqψ').symm) ≫
          eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hsndEqC') =
          eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hsndEq) := by
        exact (hEqTrans (v.app ⟨op T⟩).toFunctor
          (hptEq2.trans hsndEqψ').symm hsndEqC').trans
          (congrArg (fun p => eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj p))
            (show (((hptEq2.trans hsndEqψ').symm).trans hsndEqC') = hsndEq from
              Subsingleton.elim _ _))
      simp only [Category.assoc, htrail3]
    have isoU'U : tripleU' ≅ tripleU := by
      refine Limits.CategoricalPullback.mkIso (Iso.refl _) (eqToIso hsndEqC') ?_
      rw [htiso', htiso, heqIsoHom, hmapEqToHom]
      simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp]
      rw [hsIsoEq]
      simp only [Category.assoc]
    have pointOfU' : R.pointOf tripleU' = R.pointOf tripleU :=
      R.pointOf_eq_iff.mpr ⟨isoU'U⟩
    have pointOfU'e : R.pointOf tripleU' = e.hom.app (op T) cMap' := by
      have h1 : R.pointOf tripleU' =
          R.pointOf (R.objOf (e.hom.app (op T) cMap')) :=
        R.pointOf_eq_iff.mpr ⟨isoU'chosen ≪≫ (hαR c'Obj).some ≪≫
          eqToIso (congrArg R.objOf (congrArg (e.hom.app (op T)) hcMap'pt))⟩
      rw [R.pointOf_objOf] at h1
      exact h1
    have hcMap'eq : cMap' = cMap :=
      heinj (pointOfU'e.symm.trans (pointOfU'.trans hcEq.symm))
    have hcObjEq : c'Obj = cObj :=
      congrArg (fun m => (show (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩ from
        ⟨⟨m⟩⟩)) hcMap'eq
    let φ'adj : (vP.app ⟨op T⟩).toFunctor.obj aObj ≅
        (vP.app ⟨op T⟩).toFunctor.obj cObj :=
      φ' ≪≫ eqToIso (congrArg (vP.app ⟨op T⟩).toFunctor.obj hcObjEq)
    have hφ'adjhom : φ'adj.hom =
        φ'.hom ≫ eqToHom (congrArg (vP.app ⟨op T⟩).toFunctor.obj hcObjEq) := by
      show (φ' ≪≫ eqToIso (congrArg (vP.app ⟨op T⟩).toFunctor.obj hcObjEq)).hom = _
      simp only [Iso.trans_hom, heqIsoHom]
    have htrail4 : sIso'.hom ≫
        eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hptEq2) ≫
        eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
          (congrArg (fun x => (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
            ⟨⟨pt (yoneda.obj P) x ≫ gP⟩⟩)) hcObjEq)) =
        sIso.hom ≫ eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hsndEqUC) := by
      rw [hsIso'Hom, hsIsoHom]
      have htrail5 : eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
          (hptEq2.trans hsndEqψ').symm) ≫
          eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hptEq2) ≫
          eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
            (congrArg (fun x => (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
              ⟨⟨pt (yoneda.obj P) x ≫ gP⟩⟩)) hcObjEq)) =
          eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hsndEq) ≫
            eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hsndEqUC) := by
        exact (((congrArg
          (fun w => eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
            (hptEq2.trans hsndEqψ').symm) ≫ w)
          (hEqTrans (v.app ⟨op T⟩).toFunctor hptEq2
            (congrArg (fun x =>
              (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
                ⟨⟨pt (yoneda.obj P) x ≫ gP⟩⟩)) hcObjEq))).trans
          (hEqTrans (v.app ⟨op T⟩).toFunctor (hptEq2.trans hsndEqψ').symm
            (hptEq2.trans (congrArg (fun x =>
              (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
                ⟨⟨pt (yoneda.obj P) x ≫ gP⟩⟩)) hcObjEq)))).trans
          (congrArg (fun p => eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj p))
            (show ((hptEq2.trans hsndEqψ').symm).trans
              (hptEq2.trans (congrArg (fun x =>
                (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
                  ⟨⟨pt (yoneda.obj P) x ≫ gP⟩⟩)) hcObjEq)) =
              hsndEq.trans hsndEqUC from Subsingleton.elim _ _))).trans
          (hEqTrans (v.app ⟨op T⟩).toFunctor hsndEq hsndEqUC).symm
      simp only [Category.assoc, htrail5]
    have hkeyAdj : (g.app ⟨op T⟩).toFunctor.map φ'adj.hom ≫ (αobj cObj).hom =
        (αobj aObj).hom ≫
          eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hptEq) ≫ sIso.hom ≫
          eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hsndEqUC) := by
      have hαc : (g.app ⟨op T⟩).toFunctor.map
            (eqToHom (congrArg (vP.app ⟨op T⟩).toFunctor.obj hcObjEq)) ≫
            (αobj cObj).hom =
          (αobj c'Obj).hom ≫
            eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
              (congrArg (fun x => (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
                ⟨⟨pt (yoneda.obj P) x ≫ gP⟩⟩)) hcObjEq)) :=
        hα_congr hcObjEq
      calc (g.app ⟨op T⟩).toFunctor.map φ'adj.hom ≫ (αobj cObj).hom
          = (g.app ⟨op T⟩).toFunctor.map φ'.hom ≫
              ((g.app ⟨op T⟩).toFunctor.map
                (eqToHom (congrArg (vP.app ⟨op T⟩).toFunctor.obj hcObjEq)) ≫
                (αobj cObj).hom) := by
            rw [hφ'adjhom, CategoryTheory.Functor.map_comp, Category.assoc]
        _ = (g.app ⟨op T⟩).toFunctor.map φ'.hom ≫
              ((αobj c'Obj).hom ≫
                eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
                  (congrArg (fun x =>
                    (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
                      ⟨⟨pt (yoneda.obj P) x ≫ gP⟩⟩)) hcObjEq))) := by
            rw [hαc]
        _ = ((g.app ⟨op T⟩).toFunctor.map φ'.hom ≫ (αobj c'Obj).hom) ≫
              eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
                (congrArg (fun x =>
                  (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
                    ⟨⟨pt (yoneda.obj P) x ≫ gP⟩⟩)) hcObjEq)) := by
            rw [Category.assoc]
        _ = ((αobj aObj).hom ≫
              eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hptEq) ≫ sIso'.hom ≫
              eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hptEq2)) ≫
              eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
                (congrArg (fun x =>
                  (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
                    ⟨⟨pt (yoneda.obj P) x ≫ gP⟩⟩)) hcObjEq)) := by
            rw [hkey]
        _ = (αobj aObj).hom ≫
              eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hptEq) ≫ sIso.hom ≫
              eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj hsndEqUC) := by
            simp only [Category.assoc, htrail4]
    have hgφ'adj : (g.app ⟨op T⟩).toFunctor.map φ'adj.hom =
        (g.app ⟨op T⟩).toFunctor.map φiso.hom :=
      (cancel_mono (αobj cObj).hom).mp (hkeyAdj.trans hwUC2.symm)
    let τ : (vP.app ⟨op T⟩).toFunctor.obj aObj ≅
        (vP.app ⟨op T⟩).toFunctor.obj aObj :=
      φ'adj ≪≫ φiso.symm
    have hgτ : (g.app ⟨op T⟩).toFunctor.map τ.hom = 𝟙 _ := by
      have hτhom : τ.hom = φ'adj.hom ≫ φiso.inv := by
        show (φ'adj ≪≫ φiso.symm).hom = _
        simp only [Iso.trans_hom, Iso.symm_hom]
      rw [hτhom, CategoryTheory.Functor.map_comp, hgφ'adj]
      have hh : ((g.app ⟨op T⟩).toFunctor.mapIso φiso).hom ≫
          ((g.app ⟨op T⟩).toFunctor.mapIso φiso).inv = 𝟙 _ := Iso.hom_inv_id _
      simpa only [CategoryTheory.Functor.mapIso_inv, CategoryTheory.Functor.mapIso_hom]
        using hh
    have hτid : τ.hom = 𝟙 _ := by
      have hstab : ∀ (T : Scheme.{u}) (x : W'.toSchPseudofunctor.obj ⟨op T⟩),
          Function.Bijective (fun (α : x ⟶ x) =>
            (g.app ⟨op T⟩).toFunctor.map α) :=
        (isStabilizerPreserving_iff g).mp hg_stab
      apply (hstab T ((vP.app ⟨op T⟩).toFunctor.obj aObj)).injective
      show (g.app ⟨op T⟩).toFunctor.map τ.hom =
        (g.app ⟨op T⟩).toFunctor.map (𝟙 _)
      rw [hgτ, CategoryTheory.Functor.map_id]
    have hφhom : φ'adj.hom = φiso.hom := by
      have h3 : τ.hom ≫ φiso.hom = φ'adj.hom := by
        show (φ'adj ≪≫ φiso.symm).hom ≫ φiso.hom = φ'adj.hom
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
          Category.comp_id]
      simp only [hτid, Category.id_comp] at h3
      exact h3.symm
    have iso2 : cP''t ≅ cP' := by
      refine Limits.CategoricalPullback.mkIso (Iso.refl _) (eqToIso hcObjEq) ?_
      simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp,
        heqIsoHom, hmapEqToHom]
      show φiso.hom =
        φ'.hom ≫ eqToHom (congrArg (vP.app ⟨op T⟩).toFunctor.obj hcObjEq)
      rw [← hφ'adjhom]
      exact hφhom.symm
    have hptEqP : RrepP.pointOf cP'' = RrepP.pointOf cP' :=
      RrepP.pointOf_eq_iff.mpr ⟨hisoct.symm ≪≫ iso2⟩
    apply hinjP
    rw [← RrepP.pointOf_objOf (εP.hom.app (op T) r'), hrεP]
    exact hptEqP
  refine IsPullback.mk' hψsource ?_ ?_
  · intro T φ φ' h1 h2
    have h1' : φ ≫ ψ = φ' ≫ ψ := h1
    have h2' : φ ≫ GP.source = φ' ≫ GP.source := h2
    obtain ⟨r, hr, huniq⟩ := hsrcPull (φ ≫ ψ) (φ ≫ GP.source)
      (by simp only [Category.assoc, hψsource])
    have e1 : φ = r := huniq φ ⟨rfl, rfl⟩
    have e2 : φ' = r := by
      apply huniq
      exact ⟨h1'.symm, h2'.symm⟩
    rw [e1, e2]
  · intro T a b hab
    obtain ⟨r, hr, -⟩ := hsrcPull a b hab
    exact ⟨r, hr.1, hr.2⟩

end HodgeAtoms.Stack
