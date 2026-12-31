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
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_groupoid_hom_arrow_pullback_package_psi_construction
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_groupoid_hom_arrow_pullback_package_source_pullback

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The map on arrow schemes induced between the relation groupoids of a presentation and of
its 2-cartesian pullback along a stabilizer-preserving morphism (Stacks Project, Tags 0DUQ
and 0DU9): it commutes with source, target, unit, inverse and composition, both the source
and the target squares over the pullback presentation are cartesian, and an arrow of the
pullback relation groupoid whose image has equal source and target has itself equal source
and target. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_groupoid_hom_arrow_pullback_package"]
theorem wellNighAffine_coarseInduced_etale_groupoidHom_arrowPullbackPackage
    (W' W : StackInGroupoids.{u}) (V P : Scheme.{u})
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (vP : StackInGroupoids.Hom (schemeStack P) W')
    (g : StackInGroupoids.Hom W' W) (gP : P ⟶ V)
    (hg_stab : IsStabilizerPreserving g)
    (hcart : ∃ (R : SpaceRep g v) (e : yoneda.obj P ≅ R.space),
      e.hom ≫ R.toBase = yoneda.map gP ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((ofPresheafHom e.hom).vcomp
          (R.bicategoricalEquivalence.hom.vcomp
            (TauCeti.Stack.twoFiberProduct.fst g v))) vP))
    (hsquare : Nonempty (Pseudofunctor.StrongTrans.Modification
      (vP.vcomp g)
      ((ofPresheafHom (yoneda.map gP)).vcomp v)))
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
    ∃ ψ : SP ⟶ S,
      ψ ≫ GA.source = GP.source ≫ gP ∧
      ψ ≫ GA.target = GP.target ≫ gP ∧
      GP.unit ≫ ψ = gP ≫ GA.unit ∧
      (∀ {T : Scheme.{u}} (r : T ⟶ SP), r ≫ GP.inverse ≫ ψ = r ≫ ψ ≫ GA.inverse) ∧
      (∀ {T : Scheme.{u}} (p q : T ⟶ SP) (h : p ≫ GP.target = q ≫ GP.source)
        (h' : p ≫ ψ ≫ GA.target = q ≫ ψ ≫ GA.source),
        (CategoryTheory.Limits.pullback.lift p q h ≫ GP.composition) ≫ ψ =
          CategoryTheory.Limits.pullback.lift (p ≫ ψ) (q ≫ ψ) h' ≫ GA.composition) ∧
      IsPullback ψ GP.source GA.source gP ∧
      IsPullback ψ GP.target GA.target gP ∧
      ∀ {T : Scheme.{u}} (r : T ⟶ SP),
        r ≫ ψ ≫ GA.source = r ≫ ψ ≫ GA.target → r ≫ GP.source = r ≫ GP.target := by
  obtain ⟨R, e, heP, ⟨μ⟩⟩ := hcart
  obtain ⟨ψ, hψsource, hψtarget, hψunit, hψinv, hψcomp, hψpt⟩ :=
    wellNighAffine_coarseInduced_etale_groupoidHom_arrowPullbackPackage_psiConstruction
      W' W V P v vP g gP R e heP μ S SP Rrep ε GA hsS htS hmatchS RrepP εP GP hsP
      htP hmatchP
  have hsrcPb : IsPullback ψ GP.source GA.source gP :=
    wellNighAffine_coarseInduced_etale_groupoidHom_arrowPullbackPackage_sourcePullback
      W' W V P v vP g gP hg_stab R e heP μ S SP Rrep ε GA hsS htS hmatchS RrepP εP
      GP hsP htP hmatchP ψ hψsource hψpt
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
  have hε_inv_hom : ∀ {T : Scheme.{u}} (x : (yoneda.obj S).obj (op T)),
      ε.inv.app (op T) (ε.hom.app (op T) x) = x := by
    intro T x
    have key := ConcreteCategory.congr_hom (congrArg
      (fun α : yoneda.obj S ⟶ yoneda.obj S => α.app (op T)) ε.hom_inv_id) x
    simpa [NatTrans.comp_app, ConcreteCategory.comp_apply] using key
  have hεP_inv_hom : ∀ {T : Scheme.{u}} (x : (yoneda.obj SP).obj (op T)),
      εP.inv.app (op T) (εP.hom.app (op T) x) = x := by
    intro T x
    have key := ConcreteCategory.congr_hom (congrArg
      (fun α : yoneda.obj SP ⟶ yoneda.obj SP => α.app (op T)) εP.hom_inv_id) x
    simpa [NatTrans.comp_app, ConcreteCategory.comp_apply] using key
  have hεP_hom_inv : ∀ {T : Scheme.{u}} (x : RrepP.space.obj (op T)),
      εP.hom.app (op T) (εP.inv.app (op T) x) = x := by
    intro T x
    have key := ConcreteCategory.congr_hom (congrArg
      (fun α : RrepP.space ⟶ RrepP.space => α.app (op T)) εP.inv_hom_id) x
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
  have heqIsoHom : ∀ {C : Type (u + 1)} [Category.{u} C] {x y : C} (h : x = y),
      (eqToIso h).hom = eqToHom h := by
    intro C _ x y h
    cases h
    rfl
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
  have heqIsoInv : ∀ {C : Type (u + 1)} [Category.{u} C] {x y : C} (h : x = y),
      (eqToIso h).inv = eqToHom h.symm := by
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
  have hstab : ∀ (T : Scheme.{u}) (x : W'.toSchPseudofunctor.obj ⟨op T⟩),
      Function.Bijective (fun (α : x ⟶ x) =>
        (g.app ⟨op T⟩).toFunctor.map α) :=
    (isStabilizerPreserving_iff g).mp hg_stab
  have hswapIso_gen : ∀ {U : Scheme.{u}} {Y : StackInGroupoids.{u}}
      (a : StackInGroupoids.Hom (schemeStack U) Y) {T : Scheme.{u}}
      {c d : Limits.CategoricalPullback (a.app ⟨op T⟩).toFunctor (a.app ⟨op T⟩).toFunctor}
      (e : c ≅ d),
      (⟨c.snd, c.fst, c.iso.symm⟩ :
        Limits.CategoricalPullback (a.app ⟨op T⟩).toFunctor (a.app ⟨op T⟩).toFunctor) ≅
        ⟨d.snd, d.fst, d.iso.symm⟩ := by
    intro U Y a T c d e
    refine Limits.CategoricalPullback.mkIso
      ((Limits.CategoricalPullback.π₂ _ _).mapIso e) ((Limits.CategoricalPullback.π₁ _ _).mapIso e) ?_
    change (a.app ⟨op T⟩).toFunctor.map e.hom.snd ≫ d.iso.inv =
      c.iso.inv ≫ (a.app ⟨op T⟩).toFunctor.map e.hom.fst
    have hw := e.hom.w
    rw [← cancel_epi c.iso.hom, ← cancel_mono d.iso.hom]
    simp [Category.assoc, hw]
  have hswapSwap_gen : ∀ {U : Scheme.{u}} {Y : StackInGroupoids.{u}}
      (a : StackInGroupoids.Hom (schemeStack U) Y) {T : Scheme.{u}}
      (c : Limits.CategoricalPullback (a.app ⟨op T⟩).toFunctor (a.app ⟨op T⟩).toFunctor),
      (⟨(⟨c.snd, c.fst, c.iso.symm⟩ :
          Limits.CategoricalPullback (a.app ⟨op T⟩).toFunctor
            (a.app ⟨op T⟩).toFunctor).snd,
        (⟨c.snd, c.fst, c.iso.symm⟩ :
          Limits.CategoricalPullback (a.app ⟨op T⟩).toFunctor
            (a.app ⟨op T⟩).toFunctor).fst,
        (⟨c.snd, c.fst, c.iso.symm⟩ :
          Limits.CategoricalPullback (a.app ⟨op T⟩).toFunctor
            (a.app ⟨op T⟩).toFunctor).iso.symm⟩ :
        Limits.CategoricalPullback (a.app ⟨op T⟩).toFunctor (a.app ⟨op T⟩).toFunctor) ≅ c := by
    intro U Y a T c
    refine Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
    simp
  have hinvP2 : GP.inverse ≫ GP.inverse = 𝟙 SP := by
    apply hinjP
    rw [hmatchP.inverse_match]
    have h2 := hmatchP.inverse_match (T := SP) (𝟙 SP)
    simp only [Category.id_comp] at h2
    rw [h2]
    conv_rhs => rw [← RrepP.pointOf_objOf (εP.hom.app (op SP) (𝟙 SP))]
    apply RrepP.pointOf_eq_iff.mpr
    obtain ⟨e0⟩ := RrepP.pointOf_eq_iff.mp (RrepP.pointOf_objOf (RrepP.pointOf
      (⟨(RrepP.objOf (εP.hom.app (op SP) (𝟙 SP))).snd,
        (RrepP.objOf (εP.hom.app (op SP) (𝟙 SP))).fst,
        (RrepP.objOf (εP.hom.app (op SP) (𝟙 SP))).iso.symm⟩ :
        Limits.CategoricalPullback (vP.app ⟨op SP⟩).toFunctor (vP.app ⟨op SP⟩).toFunctor)))
    exact ⟨hswapIso_gen vP e0 ≪≫ hswapSwap_gen vP _⟩
  have hinvS2 : GA.inverse ≫ GA.inverse = 𝟙 S := by
    apply hinjS
    rw [hmatchS.inverse_match]
    have h2 := hmatchS.inverse_match (T := S) (𝟙 S)
    simp only [Category.id_comp] at h2
    rw [h2]
    conv_rhs => rw [← Rrep.pointOf_objOf (ε.hom.app (op S) (𝟙 S))]
    apply Rrep.pointOf_eq_iff.mpr
    obtain ⟨e0⟩ := Rrep.pointOf_eq_iff.mp (Rrep.pointOf_objOf (Rrep.pointOf
      (⟨(Rrep.objOf (ε.hom.app (op S) (𝟙 S))).snd,
        (Rrep.objOf (ε.hom.app (op S) (𝟙 S))).fst,
        (Rrep.objOf (ε.hom.app (op S) (𝟙 S))).iso.symm⟩ :
        Limits.CategoricalPullback (v.app ⟨op S⟩).toFunctor (v.app ⟨op S⟩).toFunctor)))
    exact ⟨hswapIso_gen v e0 ≪≫ hswapSwap_gen v _⟩
  haveI : IsIso GP.inverse := ⟨⟨GP.inverse, hinvP2, hinvP2⟩⟩
  haveI : IsIso GA.inverse := ⟨⟨GA.inverse, hinvS2, hinvS2⟩⟩
  have hψtargetPb : IsPullback ψ GP.target GA.target gP := by
    have hcomm : GP.inverse ≫ ψ = ψ ≫ GA.inverse := by
      have h := hψinv (𝟙 SP)
      simpa using h
    refine hsrcPb.of_iso (asIso GP.inverse) (asIso GA.inverse) (Iso.refl _) (Iso.refl _)
      hcomm.symm ?_ ?_ ?_
    · simpa using GP.inverse_target.symm
    · simpa using GA.inverse_target.symm
    · simp
  refine ⟨ψ, hψsource, hψtarget, hψunit, hψinv, hψcomp, hsrcPb, hψtargetPb, ?_⟩
  intro T r hr
  let aMap : T ⟶ P := r ≫ GP.source
  let aObj : (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨aMap⟩⟩
  have haObjpt : pt (yoneda.obj P) aObj = aMap := hpt_mk aMap
  have hloopSrc : (r ≫ ψ) ≫ GA.source = aMap ≫ gP := by
    have hh := congrArg (fun α : yoneda.obj SP ⟶ yoneda.obj V => α.app (op T) r)
      (congrArg yoneda.map hψsource)
    have hh2 : (r ≫ ψ) ≫ GA.source = (r ≫ GP.source) ≫ gP := by
      simpa [Category.assoc] using hh
    exact hh2
  have hloopTgt : (r ≫ ψ) ≫ GA.target = aMap ≫ gP :=
    hr.symm.trans hloopSrc
  let cS : Limits.CategoricalPullback (v.app ⟨op T⟩).toFunctor
      (v.app ⟨op T⟩).toFunctor :=
    Rrep.objOf (ε.hom.app (op T) (r ≫ ψ))
  have hfstEq : cS.fst =
      (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨aMap ≫ gP⟩⟩) := by
    apply pt_injective
    show pt (yoneda.obj V) (Rrep.objOf (ε.hom.app (op T) (r ≫ ψ))).fst =
      pt (yoneda.obj V) (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
        ⟨⟨aMap ≫ gP⟩⟩)
    rw [hpt_fstS, hpt_mk]
    exact hloopSrc
  have hsndEq : cS.snd =
      (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨aMap ≫ gP⟩⟩) := by
    apply pt_injective
    show pt (yoneda.obj V) (Rrep.objOf (ε.hom.app (op T) (r ≫ ψ))).snd =
      pt (yoneda.obj V) (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
        ⟨⟨aMap ≫ gP⟩⟩)
    rw [hpt_sndS, hpt_mk]
    exact hloopTgt
  have hptEq : (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
      ⟨⟨pt (yoneda.obj P) aObj ≫ gP⟩⟩) =
      (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨aMap ≫ gP⟩⟩) :=
    congrArg (fun m => (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
      ⟨⟨m ≫ gP⟩⟩)) haObjpt
  let sLoopIso : (v.app ⟨op T⟩).toFunctor.obj
      (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
        ⟨⟨pt (yoneda.obj P) aObj ≫ gP⟩⟩) ≅
      (v.app ⟨op T⟩).toFunctor.obj
        (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
          ⟨⟨pt (yoneda.obj P) aObj ≫ gP⟩⟩) :=
    eqToIso (congrArg (v.app ⟨op T⟩).toFunctor.obj (hptEq.trans hfstEq.symm)) ≪≫
      cS.iso ≪≫
      (eqToIso (congrArg (v.app ⟨op T⟩).toFunctor.obj
        (hptEq.trans hsndEq.symm))).symm
  have hsLoopHom : sLoopIso.hom =
      eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj (hptEq.trans hfstEq.symm)) ≫
        cS.iso.hom ≫
        eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
          (hptEq.trans hsndEq.symm).symm) := by
    show (eqToIso (congrArg (v.app ⟨op T⟩).toFunctor.obj
        (hptEq.trans hfstEq.symm)) ≪≫ cS.iso ≪≫
      (eqToIso (congrArg (v.app ⟨op T⟩).toFunctor.obj
        (hptEq.trans hsndEq.symm))).symm).hom = _
    simp only [Iso.trans_hom, heqIsoHom, Iso.symm_hom, heqIsoInv]
  obtain ⟨θ, hθ⟩ := (hstab T ((vP.app ⟨op T⟩).toFunctor.obj aObj)).2
    ((αobj aObj).hom ≫ sLoopIso.hom ≫ (αobj aObj).inv)
  have hθ' : (g.app ⟨op T⟩).toFunctor.map θ =
      (αobj aObj).hom ≫ sLoopIso.hom ≫ (αobj aObj).inv := hθ
  haveI := W'.isGroupoid T
  haveI : IsIso θ := CategoryTheory.IsGroupoid.all_isIso _
  let cP2 : Limits.CategoricalPullback (vP.app ⟨op T⟩).toFunctor
      (vP.app ⟨op T⟩).toFunctor := ⟨aObj, aObj, asIso θ⟩
  have hsLoopEq : (ψobj cP2).iso.hom = sLoopIso.hom := by
    have hψ2hom : (ψobj cP2).iso.hom =
        (αobj aObj).inv ≫ ((g.app ⟨op T⟩).toFunctor.map θ ≫ (αobj aObj).hom) := by
      rw [hψobj_iso]
      show (((αobj aObj).symm ≪≫ (g.app ⟨op T⟩).toFunctor.mapIso (asIso θ) ≪≫
          αobj aObj).hom) =
        (αobj aObj).inv ≫ ((g.app ⟨op T⟩).toFunctor.map θ ≫ (αobj aObj).hom)
      simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
        asIso_hom, Category.assoc]
    rw [hψ2hom, hθ']
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hisoΨcP2 : ψobj cP2 ≅ cS := by
    refine Limits.CategoricalPullback.mkIso
      (eqToIso (hptEq.trans hfstEq.symm)) (eqToIso (hptEq.trans hsndEq.symm)) ?_
    rw [heqIsoHom, heqIsoHom, hmapEqToHom, hmapEqToHom, hsLoopEq, hsLoopHom]
    have htrailF : eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
        (hptEq.trans hsndEq.symm).symm) ≫
        eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj
          (hptEq.trans hsndEq.symm)) = 𝟙 _ := by
      exact (hEqTrans (v.app ⟨op T⟩).toFunctor (hptEq.trans hsndEq.symm).symm
        (hptEq.trans hsndEq.symm)).trans
        (congrArg (fun p => eqToHom (congrArg (v.app ⟨op T⟩).toFunctor.obj p))
          (show ((hptEq.trans hsndEq.symm).symm).trans (hptEq.trans hsndEq.symm) =
            (show cS.snd = cS.snd from rfl) from Subsingleton.elim _ _))
    simp only [Category.assoc, htrailF, Category.comp_id]
  let r2 : T ⟶ SP := εP.inv.app (op T) (RrepP.pointOf cP2)
  have hr2εP : εP.hom.app (op T) r2 = RrepP.pointOf cP2 := hεP_hom_inv _
  have hr2src : r2 ≫ GP.source = aMap := by
    rw [← hpt_fstP r2, hr2εP]
    obtain ⟨e0⟩ := (RrepP.pointOf_eq_iff.mp (show
      RrepP.pointOf (RrepP.objOf (RrepP.pointOf cP2)) = RrepP.pointOf cP2 from
      RrepP.pointOf_objOf _))
    have hptfst : pt (yoneda.obj P) (RrepP.objOf (RrepP.pointOf cP2)).fst =
        pt (yoneda.obj P) cP2.fst :=
      Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj P) e0.hom.fst
    rw [hptfst]
    exact haObjpt
  have hr2tgt : r2 ≫ GP.target = aMap := by
    rw [← hpt_sndP r2, hr2εP]
    obtain ⟨e0⟩ := (RrepP.pointOf_eq_iff.mp (show
      RrepP.pointOf (RrepP.objOf (RrepP.pointOf cP2)) = RrepP.pointOf cP2 from
      RrepP.pointOf_objOf _))
    have hptsnd : pt (yoneda.obj P) (RrepP.objOf (RrepP.pointOf cP2)).snd =
        pt (yoneda.obj P) cP2.snd :=
      Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj P) e0.hom.snd
    rw [hptsnd]
    exact haObjpt
  have hr2ψ : r2 ≫ ψ = r ≫ ψ := by
    apply hinjS
    rw [hψpt' r2, hr2εP]
    have hεs : ε.hom.app (op T) (r ≫ ψ) = Rrep.pointOf cS :=
      (Rrep.pointOf_objOf _).symm
    rw [hεs]
    apply Rrep.pointOf_eq_iff.mpr
    have e0 : RrepP.objOf (RrepP.pointOf cP2) ≅ cP2 := by
      apply (RrepP.pointOf_eq_iff.mp ?_).some
      rw [RrepP.pointOf_objOf]
    exact ⟨(hψiso ⟨e0⟩).some ≪≫ hisoΨcP2⟩
  have huniq : r2 = r := hsrcPb.hom_ext hr2ψ hr2src
  have hgoal : r ≫ GP.target = aMap := by
    rw [← huniq]
    exact hr2tgt
  exact hgoal.symm

end HodgeAtoms.Stack
