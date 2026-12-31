module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.SpaceRepGroupoidMatch
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom

/-!
# Restricting the relation representation along a flat, locally of finite presentation morphism

Step of `finite_inertia_slice_splitting`: given a morphism `g : U' ⟶ U` of schemes that is
flat and locally of finite presentation, and the representation `Rrep` of the self 2-fibre product `h_U ×_{a,X,a} h_U` by the scheme
`R`, the restricted representation for the composite `h_U' ⟶ X` is the base change of
`Rrep` along `g`; it is represented by the pullback scheme `R' = U' ×_U R ×_U U'`, whose
projections are flat and locally of finite presentation, and the groupoid structure of
`R ⇒ U` restricts to `R'`, transported to `R` along the projection `jR : R' ⟶ R`.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private theorem schemeStack_hom_unique {W : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
    {x y : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩} (f g : x ⟶ y) : f = g := by
  obtain ⟨x⟩ := x
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  obtain ⟨y⟩ := y
  obtain ⟨f⟩ := f
  obtain ⟨g⟩ := g
  congr

private def naturality_w_objFun {X : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {a : StackInGroupoids.Hom (schemeStack U) X} {g : U' ⟶ U}
    {Rrep : SpaceRep a a} {R R' : Scheme.{u}} {ε : yoneda.obj R ≅ Rrep.space}
    {s t : R ⟶ U} {s' t' : R' ⟶ U'} {jR : R' ⟶ R}
    (hεs : ε.hom ≫ Rrep.toSource = yoneda.map s)
    (hεt : ε.hom ≫ Rrep.toBase = yoneda.map t)
    (hjS : jR ≫ s = s' ≫ g) (hjT : jR ≫ t = t' ≫ g) :
    ∀ b : Scheme.{u}ᵒᵖ,
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R')).obj ⟨b⟩ ⥤
        CategoricalPullback (((schemeStackMap g).vcomp a).app ⟨b⟩).toFunctor
          (((schemeStackMap g).vcomp a).app ⟨b⟩).toFunctor := fun b =>
  { obj := fun x =>
      let m := x.down.as
      let oR := Rrep.objOf (ε.hom.app b (m ≫ jR))
      have keyS : Rrep.toSource.app b (ε.hom.app b (m ≫ jR)) = m ≫ jR ≫ s := by
        have htmp := congrArg (fun τ => τ.app b (m ≫ jR)) hεs
        simpa using htmp
      have keyT : Rrep.toBase.app b (ε.hom.app b (m ≫ jR)) = m ≫ jR ≫ t := by
        have htmp := congrArg (fun τ => τ.app b (m ≫ jR)) hεt
        simpa using htmp
      have hptS : m ≫ s' ≫ g = pt (yoneda.obj U) oR.fst := by
        calc m ≫ s' ≫ g = m ≫ jR ≫ s := by rw [← hjS]
          _ = Rrep.toSource.app b (ε.hom.app b (m ≫ jR)) := keyS.symm
          _ = pt (yoneda.obj U) oR.fst := by
                rw [SpaceRep.toSource_app]
                rfl
      have hptT : m ≫ t' ≫ g = pt (yoneda.obj U) oR.snd := by
        calc m ≫ t' ≫ g = m ≫ jR ≫ t := by rw [← hjT]
          _ = Rrep.toBase.app b (ε.hom.app b (m ≫ jR)) := keyT.symm
          _ = pt (yoneda.obj U) oR.snd := by
                rw [SpaceRep.toBase_app]
                rfl
      have hfstEq : (⟨⟨m ≫ s' ≫ g⟩⟩ :
          (schemeStack U).toSchPseudofunctor.obj ⟨b⟩) = oR.fst := by
        apply pt_injective (P := yoneda.obj U)
        exact hptS
      have hsndEq : (⟨⟨m ≫ t' ≫ g⟩⟩ :
          (schemeStack U).toSchPseudofunctor.obj ⟨b⟩) = oR.snd := by
        apply pt_injective (P := yoneda.obj U)
        exact hptT
      ⟨⟨⟨m ≫ s'⟩⟩, ⟨⟨m ≫ t'⟩⟩,
        eqToIso (congrArg (a.app ⟨b⟩).toFunctor.obj hfstEq) ≪≫ oR.iso ≪≫
          eqToIso (congrArg (a.app ⟨b⟩).toFunctor.obj hsndEq).symm⟩
    map := fun {x y} f => by
      have hxy : x = y := by
        obtain ⟨x⟩ := x
        obtain ⟨x⟩ := x
        obtain ⟨y⟩ := y
        obtain ⟨y⟩ := y
        obtain ⟨f⟩ := f
        subst f
        rfl
      subst hxy
      exact 𝟙 _
    map_id := by
      intro x
      apply CategoricalPullback.hom_ext <;> apply schemeStack_hom_unique
    map_comp := by
      intro x y z f g'
      apply CategoricalPullback.hom_ext <;> apply schemeStack_hom_unique }

private theorem naturality_w_aux1 {X : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {a : StackInGroupoids.Hom (schemeStack U) X} {g : U' ⟶ U}
    {Rrep : SpaceRep a a} {R R' : Scheme.{u}} {ε : yoneda.obj R ≅ Rrep.space}
    {s t : R ⟶ U} {s' t' : R' ⟶ U'} {jR : R' ⟶ R}
    (hεs : ε.hom ≫ Rrep.toSource = yoneda.map s)
    (hεt : ε.hom ≫ Rrep.toBase = yoneda.map t)
    (hjS : jR ≫ s = s' ≫ g) (hjT : jR ≫ t = t' ≫ g)
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
    (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R')).obj ⟨b⟩)
    (fstEq : ((((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
        (yoneda.obj R')).map u.toLoc).toFunctor ⋙ (naturality_w_objFun hεs hεt hjS hjT b')).obj x).fst =
      (((naturality_w_objFun hεs hεt hjS hjT b) ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
        ((schemeStackMap g).vcomp a) ((schemeStackMap g).vcomp a) u).obj x).fst)
    (sndEq : ((((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
        (yoneda.obj R')).map u.toLoc).toFunctor ⋙ (naturality_w_objFun hεs hεt hjS hjT b')).obj x).snd =
      (((naturality_w_objFun hεs hεt hjS hjT b) ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
        ((schemeStackMap g).vcomp a) ((schemeStackMap g).vcomp a) u).obj x).snd)
    (hfstEq : ∀ (b : Scheme.{u}ᵒᵖ)
      (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R')).obj ⟨b⟩),
      (⟨⟨x.down.as ≫ s' ≫ g⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩) =
        (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).fst)
    (hsndEq : ∀ (b : Scheme.{u}ᵒᵖ)
      (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R')).obj ⟨b⟩),
      (⟨⟨x.down.as ≫ t' ≫ g⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩) =
        (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).snd)
    (hεnat : ε.hom.app b'
        ((((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (yoneda.obj R')).map u.toLoc).toFunctor.obj x).down.as ≫ jR) =
      Rrep.space.map u (ε.hom.app b (x.down.as ≫ jR))) :
    (((schemeStackMap g).vcomp a).app ⟨b'⟩).toFunctor.map (eqToIso fstEq).hom ≫
        (((naturality_w_objFun hεs hεt hjS hjT b) ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
          ((schemeStackMap g).vcomp a) ((schemeStackMap g).vcomp a) u).obj x).iso.hom
    = (a.app ⟨b'⟩).toFunctor.map
        (((schemeStackMap g).app ⟨b'⟩).toFunctor.map (eqToHom fstEq)) ≫
      (a.app ⟨b'⟩).toFunctor.map
        (eqToHom (congrArg (fun w : b'.unop ⟶ U =>
          (⟨⟨w⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨b'⟩))
          (Category.assoc u.unop (pt (yoneda.obj U') ((naturality_w_objFun hεs hεt hjS hjT b).obj x).fst) g))) ≫
      (a.naturality u.toLoc).hom.toNatTrans.app
        (((schemeStackMap g).app ⟨b⟩).toFunctor.obj ((naturality_w_objFun hεs hεt hjS hjT b).obj x).fst) ≫
      (((a.app ⟨b⟩).toFunctor ⋙ (X.toSchPseudofunctor.map u.toLoc).toFunctor).map
          (eqToHom (hfstEq b x)) ≫
        (X.toSchPseudofunctor.map u.toLoc).toFunctor.map
          (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).iso.hom ≫
        ((a.app ⟨b⟩).toFunctor ⋙ (X.toSchPseudofunctor.map u.toLoc).toFunctor).map
          (eqToHom (hsndEq b x).symm)) ≫
      (a.naturality u.toLoc).inv.toNatTrans.app
        (((schemeStackMap g).app ⟨b⟩).toFunctor.obj ((naturality_w_objFun hεs hεt hjS hjT b).obj x).snd) ≫
      (a.app ⟨b'⟩).toFunctor.map
        (eqToHom (congrArg (fun w : b'.unop ⟶ U =>
          (⟨⟨w⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨b'⟩))
          (Category.assoc u.unop (pt (yoneda.obj U') ((naturality_w_objFun hεs hεt hjS hjT b).obj x).snd) g)).symm) ≫
      (a.app ⟨b'⟩).toFunctor.map
        (((schemeStackMap g).app ⟨b'⟩).toFunctor.map (eqToHom sndEq)) := by
  classical
  have hdisc : ∀ {W : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩} (f g : x ⟶ y), f = g :=
    fun f g => schemeStack_hom_unique f g
  set objFun := naturality_w_objFun hεs hεt hjS hjT with hobjFun_def
  have hobjFun_iso_hom : ∀ (b : Scheme.{u}ᵒᵖ)
      (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R')).obj ⟨b⟩),
      ((objFun b).obj x).iso.hom =
        eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj (hfstEq b x)) ≫
          (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).iso.hom ≫
          eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj (hsndEq b x)).symm :=
    fun b x => rfl
  have hgnat_hom : ∀ y : (schemeStack U').toSchPseudofunctor.obj ⟨b⟩,
      ((schemeStackMap g).naturality u.toLoc).hom.toNatTrans.app y =
        eqToHom (congrArg (fun w : b'.unop ⟶ U =>
          (⟨⟨w⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨b'⟩))
          (Category.assoc u.unop (pt (yoneda.obj U') y) g)) :=
    fun y => hdisc _ _
  have hgnat_inv : ∀ y : (schemeStack U').toSchPseudofunctor.obj ⟨b⟩,
      ((schemeStackMap g).naturality u.toLoc).inv.toNatTrans.app y =
        eqToHom (congrArg (fun w : b'.unop ⟶ U =>
          (⟨⟨w⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨b'⟩))
          (Category.assoc u.unop (pt (yoneda.obj U') y) g)).symm :=
    fun y => hdisc _ _
  have hclegnat_hom : ∀ y : (schemeStack U').toSchPseudofunctor.obj ⟨b⟩,
      (((schemeStackMap g).vcomp a).naturality u.toLoc).hom.toNatTrans.app y =
        (a.app ⟨b'⟩).toFunctor.map
          (((schemeStackMap g).naturality u.toLoc).hom.toNatTrans.app y) ≫
        (a.naturality u.toLoc).hom.toNatTrans.app
          (((schemeStackMap g).app ⟨b⟩).toFunctor.obj y) :=
    fun y => Pseudofunctor.StrongTrans.comp_naturality_hom_app
      (schemeStackMap g) a u.toLoc y
  have hclegnat_inv : ∀ y : (schemeStack U').toSchPseudofunctor.obj ⟨b⟩,
      (((schemeStackMap g).vcomp a).naturality u.toLoc).inv.toNatTrans.app y =
        (a.naturality u.toLoc).inv.toNatTrans.app
          (((schemeStackMap g).app ⟨b⟩).toFunctor.obj y) ≫
        (a.app ⟨b'⟩).toFunctor.map
          (((schemeStackMap g).naturality u.toLoc).inv.toNatTrans.app y) :=
    fun y => Pseudofunctor.StrongTrans.comp_naturality_inv_app
      (schemeStackMap g) a u.toLoc y
  have step1 : (((schemeStackMap g).vcomp a).app ⟨b'⟩).toFunctor.map (eqToIso fstEq).hom =
      eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj
        (congrArg ((schemeStackMap g).app ⟨b'⟩).toFunctor.obj fstEq)) := by
    have h1 : ((schemeStackMap g).app ⟨b'⟩).toFunctor.map (eqToHom fstEq) =
        eqToHom (congrArg ((schemeStackMap g).app ⟨b'⟩).toFunctor.obj
          fstEq) := eqToHom_map _ _
    have h2 : (a.app ⟨b'⟩).toFunctor.map
          (eqToHom (congrArg ((schemeStackMap g).app ⟨b'⟩).toFunctor.obj
            fstEq)) =
        eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj
          (congrArg ((schemeStackMap g).app ⟨b'⟩).toFunctor.obj fstEq)) :=
      eqToHom_map _ _
    exact (congrArg (a.app ⟨b'⟩).toFunctor.map h1).trans h2
  have step2 : (((schemeStackMap g).vcomp a).app ⟨b'⟩).toFunctor.map (eqToIso sndEq).hom =
      eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj
        (congrArg ((schemeStackMap g).app ⟨b'⟩).toFunctor.obj sndEq)) := by
    have h1 : ((schemeStackMap g).app ⟨b'⟩).toFunctor.map (eqToHom sndEq) =
        eqToHom (congrArg ((schemeStackMap g).app ⟨b'⟩).toFunctor.obj
          sndEq) := eqToHom_map _ _
    have h2 : (a.app ⟨b'⟩).toFunctor.map
          (eqToHom (congrArg ((schemeStackMap g).app ⟨b'⟩).toFunctor.obj
            sndEq)) =
        eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj
          (congrArg ((schemeStackMap g).app ⟨b'⟩).toFunctor.obj sndEq)) :=
      eqToHom_map _ _
    exact (congrArg (a.app ⟨b'⟩).toFunctor.map h1).trans h2
  rw [step1]
  simp only [Functor.comp_obj]
  rw [TauCeti.Stack.twoFiberProduct.map_obj_iso]
  simp only [hobjFun_iso_hom, hεnat,
    TauCeti.Stack.twoFiberProduct.mapIso_hom,
    hclegnat_hom, hclegnat_inv,
    hgnat_hom, hgnat_inv, Functor.map_comp]
  erw [Functor.map_comp (X.toSchPseudofunctor.map u.toLoc).toFunctor
      (eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj (hfstEq b x)))
      ((Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).iso.hom ≫
        eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj (hsndEq b x)).symm),
    Functor.map_comp (X.toSchPseudofunctor.map u.toLoc).toFunctor
      ((Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).iso.hom)
      (eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj (hsndEq b x)).symm),
    ← eqToHom_map (a.app ⟨b⟩).toFunctor (hfstEq b x),
    ← eqToHom_map (a.app ⟨b⟩).toFunctor (hsndEq b x).symm,
    ← Functor.comp_map (F := (a.app ⟨b⟩).toFunctor)
      (G := (X.toSchPseudofunctor.map u.toLoc).toFunctor) (f := eqToHom (hfstEq b x)),
    ← Functor.comp_map (F := (a.app ⟨b⟩).toFunctor)
      (G := (X.toSchPseudofunctor.map u.toLoc).toFunctor) (f := eqToHom (hsndEq b x).symm)]
  try erw [eqToHom_map ((schemeStackMap g).app ⟨b'⟩).toFunctor _]
  try erw [eqToHom_map ((schemeStackMap g).app ⟨b'⟩).toFunctor _]
  try erw [eqToHom_map (a.app ⟨b'⟩).toFunctor _]
  try erw [eqToHom_map (a.app ⟨b'⟩).toFunctor _]
  try erw [eqToHom_map (a.app ⟨b'⟩).toFunctor _]
  try erw [eqToHom_map (a.app ⟨b'⟩).toFunctor _]
  try erw [eqToHom_map (a.app ⟨b'⟩).toFunctor _]
  try erw [eqToHom_map (a.app ⟨b'⟩).toFunctor _]
  simp only [Category.assoc, eqToHom_trans]
  erw [Category.comp_id]
  erw [Category.comp_id]
  erw [Category.comp_id]
  erw [Category.assoc]
  rfl

private theorem naturality_w_aux2 {X : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {a : StackInGroupoids.Hom (schemeStack U) X} {g : U' ⟶ U}
    {Rrep : SpaceRep a a} {R R' : Scheme.{u}} {ε : yoneda.obj R ≅ Rrep.space}
    {s t : R ⟶ U} {s' t' : R' ⟶ U'} {jR : R' ⟶ R}
    (hεs : ε.hom ≫ Rrep.toSource = yoneda.map s)
    (hεt : ε.hom ≫ Rrep.toBase = yoneda.map t)
    (hjS : jR ≫ s = s' ≫ g) (hjT : jR ≫ t = t' ≫ g)
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
    (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R')).obj ⟨b⟩)
    (fstEq : ((((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
        (yoneda.obj R')).map u.toLoc).toFunctor ⋙ (naturality_w_objFun hεs hεt hjS hjT b')).obj x).fst =
      (((naturality_w_objFun hεs hεt hjS hjT b) ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
        ((schemeStackMap g).vcomp a) ((schemeStackMap g).vcomp a) u).obj x).fst)
    (sndEq : ((((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
        (yoneda.obj R')).map u.toLoc).toFunctor ⋙ (naturality_w_objFun hεs hεt hjS hjT b')).obj x).snd =
      (((naturality_w_objFun hεs hεt hjS hjT b) ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
        ((schemeStackMap g).vcomp a) ((schemeStackMap g).vcomp a) u).obj x).snd)
    (hfstEq : ∀ (b : Scheme.{u}ᵒᵖ)
      (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R')).obj ⟨b⟩),
      (⟨⟨x.down.as ≫ s' ≫ g⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩) =
        (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).fst)
    (hsndEq : ∀ (b : Scheme.{u}ᵒᵖ)
      (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R')).obj ⟨b⟩),
      (⟨⟨x.down.as ≫ t' ≫ g⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩) =
        (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).snd) :
    eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj
        (congrArg ((schemeStackMap g).app ⟨b'⟩).toFunctor.obj fstEq)) ≫
      (a.app ⟨b'⟩).toFunctor.map
        (eqToHom (congrArg (fun w : b'.unop ⟶ U =>
          (⟨⟨w⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨b'⟩))
          (Category.assoc u.unop (pt (yoneda.obj U') ((naturality_w_objFun hεs hεt hjS hjT b).obj x).fst) g))) ≫
      (a.naturality u.toLoc).hom.toNatTrans.app
        (((schemeStackMap g).app ⟨b⟩).toFunctor.obj ((naturality_w_objFun hεs hεt hjS hjT b).obj x).fst) ≫
      (((a.app ⟨b⟩).toFunctor ⋙ (X.toSchPseudofunctor.map u.toLoc).toFunctor).map
          (eqToHom (hfstEq b x)) ≫
        (X.toSchPseudofunctor.map u.toLoc).toFunctor.map
          (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).iso.hom ≫
        ((a.app ⟨b⟩).toFunctor ⋙ (X.toSchPseudofunctor.map u.toLoc).toFunctor).map
          (eqToHom (hsndEq b x).symm)) ≫
      (a.naturality u.toLoc).inv.toNatTrans.app
        (((schemeStackMap g).app ⟨b⟩).toFunctor.obj ((naturality_w_objFun hεs hεt hjS hjT b).obj x).snd) ≫
      (a.app ⟨b'⟩).toFunctor.map
        (eqToHom (congrArg (fun w : b'.unop ⟶ U =>
          (⟨⟨w⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨b'⟩))
          (Category.assoc u.unop (pt (yoneda.obj U') ((naturality_w_objFun hεs hεt hjS hjT b).obj x).snd) g)).symm) ≫
      (a.app ⟨b'⟩).toFunctor.map
        (((schemeStackMap g).app ⟨b'⟩).toFunctor.map (eqToHom sndEq)) =
        (a.app ⟨b'⟩).toFunctor.map
        (((schemeStackMap g).app ⟨b'⟩).toFunctor.map (eqToHom fstEq)) ≫
      (a.app ⟨b'⟩).toFunctor.map
        (eqToHom (congrArg (fun w : b'.unop ⟶ U =>
          (⟨⟨w⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨b'⟩))
          (Category.assoc u.unop (pt (yoneda.obj U') ((naturality_w_objFun hεs hεt hjS hjT b).obj x).fst) g))) ≫
      (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor ⋙
          (a.app ⟨b'⟩).toFunctor).map (eqToHom (hfstEq b x)) ≫
      (a.naturality u.toLoc).hom.toNatTrans.app
        (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).fst ≫
      (X.toSchPseudofunctor.map u.toLoc).toFunctor.map
        (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).iso.hom ≫
      (a.naturality u.toLoc).inv.toNatTrans.app
        (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).snd ≫
      (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor ⋙
          (a.app ⟨b'⟩).toFunctor).map (eqToHom (hsndEq b x).symm) ≫
      (a.app ⟨b'⟩).toFunctor.map
        (eqToHom (congrArg (fun w : b'.unop ⟶ U =>
          (⟨⟨w⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨b'⟩))
          (Category.assoc u.unop (pt (yoneda.obj U') ((naturality_w_objFun hεs hεt hjS hjT b).obj x).snd) g)).symm) ≫
      (a.app ⟨b'⟩).toFunctor.map
        (((schemeStackMap g).app ⟨b'⟩).toFunctor.map (eqToHom sndEq))
 := by
  classical
  set objFun := naturality_w_objFun hεs hεt hjS hjT with hobjFun_def
  have hdF : eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj
        (congrArg ((schemeStackMap g).app ⟨b'⟩).toFunctor.obj fstEq)) =
      (a.app ⟨b'⟩).toFunctor.map
        (((schemeStackMap g).app ⟨b'⟩).toFunctor.map (eqToHom fstEq)) :=
    (eqToHom_map (a.app ⟨b'⟩).toFunctor _).symm.trans
      (congrArg (a.app ⟨b'⟩).toFunctor.map
        (eqToHom_map ((schemeStackMap g).app ⟨b'⟩).toFunctor fstEq).symm)
  simp only [Category.assoc]
  rw [hdF]
  erw [← (a.naturality u.toLoc).hom.toNatTrans.naturality_assoc,
    (a.naturality u.toLoc).inv.toNatTrans.naturality_assoc]
  rfl


private theorem naturality_w_aux3 {X : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {a : StackInGroupoids.Hom (schemeStack U) X} {g : U' ⟶ U}
    {Rrep : SpaceRep a a} {R R' : Scheme.{u}} {ε : yoneda.obj R ≅ Rrep.space}
    {s t : R ⟶ U} {s' t' : R' ⟶ U'} {jR : R' ⟶ R}
    (hεs : ε.hom ≫ Rrep.toSource = yoneda.map s)
    (hεt : ε.hom ≫ Rrep.toBase = yoneda.map t)
    (hjS : jR ≫ s = s' ≫ g) (hjT : jR ≫ t = t' ≫ g)
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
    (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R')).obj ⟨b⟩)
    (fstEq : ((((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
        (yoneda.obj R')).map u.toLoc).toFunctor ⋙ (naturality_w_objFun hεs hεt hjS hjT b')).obj x).fst =
      (((naturality_w_objFun hεs hεt hjS hjT b) ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
        ((schemeStackMap g).vcomp a) ((schemeStackMap g).vcomp a) u).obj x).fst)
    (sndEq : ((((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
        (yoneda.obj R')).map u.toLoc).toFunctor ⋙ (naturality_w_objFun hεs hεt hjS hjT b')).obj x).snd =
      (((naturality_w_objFun hεs hεt hjS hjT b) ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
        ((schemeStackMap g).vcomp a) ((schemeStackMap g).vcomp a) u).obj x).snd)
    (hfstEq : ∀ (b : Scheme.{u}ᵒᵖ)
      (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R')).obj ⟨b⟩),
      (⟨⟨x.down.as ≫ s' ≫ g⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩) =
        (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).fst)
    (hsndEq : ∀ (b : Scheme.{u}ᵒᵖ)
      (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R')).obj ⟨b⟩),
      (⟨⟨x.down.as ≫ t' ≫ g⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩) =
        (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).snd)
    (hεnat : ε.hom.app b'
        ((((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (yoneda.obj R')).map u.toLoc).toFunctor.obj x).down.as ≫ jR) =
      Rrep.space.map u (ε.hom.app b (x.down.as ≫ jR))) :
    (a.app ⟨b'⟩).toFunctor.map
        (((schemeStackMap g).app ⟨b'⟩).toFunctor.map (eqToHom fstEq)) ≫
      (a.app ⟨b'⟩).toFunctor.map
        (eqToHom (congrArg (fun w : b'.unop ⟶ U =>
          (⟨⟨w⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨b'⟩))
          (Category.assoc u.unop (pt (yoneda.obj U') ((naturality_w_objFun hεs hεt hjS hjT b).obj x).fst) g))) ≫
      (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor ⋙
          (a.app ⟨b'⟩).toFunctor).map (eqToHom (hfstEq b x)) ≫
      (a.naturality u.toLoc).hom.toNatTrans.app
        (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).fst ≫
      (X.toSchPseudofunctor.map u.toLoc).toFunctor.map
        (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).iso.hom ≫
      (a.naturality u.toLoc).inv.toNatTrans.app
        (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).snd ≫
      (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor ⋙
          (a.app ⟨b'⟩).toFunctor).map (eqToHom (hsndEq b x).symm) ≫
      (a.app ⟨b'⟩).toFunctor.map
        (eqToHom (congrArg (fun w : b'.unop ⟶ U =>
          (⟨⟨w⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨b'⟩))
          (Category.assoc u.unop (pt (yoneda.obj U') ((naturality_w_objFun hεs hεt hjS hjT b).obj x).snd) g)).symm) ≫
      (a.app ⟨b'⟩).toFunctor.map
        (((schemeStackMap g).app ⟨b'⟩).toFunctor.map (eqToHom sndEq)) =
    ((((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (yoneda.obj R')).map u.toLoc).toFunctor ⋙ (naturality_w_objFun hεs hεt hjS hjT b')).obj x).iso.hom ≫
        (((schemeStackMap g).vcomp a).app ⟨b'⟩).toFunctor.map
          (eqToIso sndEq).hom := by
  classical
  have hdisc : ∀ {W : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩} (f g : x ⟶ y), f = g :=
    fun f g => schemeStack_hom_unique f g
  set objFun := naturality_w_objFun hεs hεt hjS hjT with hobjFun_def
  have hobjFun_iso_hom : ∀ (b : Scheme.{u}ᵒᵖ)
      (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R')).obj ⟨b⟩),
      ((objFun b).obj x).iso.hom =
        eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj (hfstEq b x)) ≫
          (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).iso.hom ≫
          eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj (hsndEq b x)).symm :=
    fun b x => rfl
  have hcellS : Rrep.toSource.app b (ε.hom.app b (x.down.as ≫ jR)) =
      (x.down.as ≫ jR) ≫ s := by
    have htmp := congrArg (fun τ => τ.app b (x.down.as ≫ jR)) hεs
    simpa using htmp
  have hcellT : Rrep.toBase.app b (ε.hom.app b (x.down.as ≫ jR)) =
      (x.down.as ≫ jR) ≫ t := by
    have htmp := congrArg (fun τ => τ.app b (x.down.as ≫ jR)) hεt
    simpa using htmp
  have hptfst : pt (yoneda.obj U)
        (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).fst =
      (x.down.as ≫ jR) ≫ s :=
    (SpaceRep.toSource_app ..).symm.trans hcellS
  have hptsnd : pt (yoneda.obj U)
        (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).snd =
      (x.down.as ≫ jR) ≫ t :=
    (SpaceRep.toBase_app ..).symm.trans hcellT
  have h1fst : (Rrep.objOf (Rrep.space.map u (ε.hom.app b (x.down.as ≫ jR)))).fst =
      ((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj
        (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).fst := by
    apply pt_injective (P := yoneda.obj U)
    calc pt (yoneda.obj U)
          (Rrep.objOf (Rrep.space.map u (ε.hom.app b (x.down.as ≫ jR)))).fst
        = Rrep.toSource.app b' (Rrep.space.map u (ε.hom.app b (x.down.as ≫ jR))) :=
          (SpaceRep.toSource_app ..).symm
      _ = (yoneda.obj U).map u (Rrep.toSource.app b (ε.hom.app b (x.down.as ≫ jR))) := by
          have htmp := congrArg
            (fun τ : Rrep.space.obj b ⟶ (yoneda.obj U).obj b' =>
              τ (ε.hom.app b (x.down.as ≫ jR))) (Rrep.toSource.naturality u)
          simpa using htmp
      _ = u.unop ≫ ((x.down.as ≫ jR) ≫ s) := by simp [hcellS]
      _ = pt (yoneda.obj U)
            (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj
              (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).fst) :=
          congrArg (fun w => u.unop ≫ w) hptfst.symm
  have h1snd : (Rrep.objOf (Rrep.space.map u (ε.hom.app b (x.down.as ≫ jR)))).snd =
      ((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj
        (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).snd := by
    apply pt_injective (P := yoneda.obj U)
    calc pt (yoneda.obj U)
          (Rrep.objOf (Rrep.space.map u (ε.hom.app b (x.down.as ≫ jR)))).snd
        = Rrep.toBase.app b' (Rrep.space.map u (ε.hom.app b (x.down.as ≫ jR))) :=
          (SpaceRep.toBase_app ..).symm
      _ = (yoneda.obj U).map u (Rrep.toBase.app b (ε.hom.app b (x.down.as ≫ jR))) := by
          have htmp := congrArg
            (fun τ : Rrep.space.obj b ⟶ (yoneda.obj U).obj b' =>
              τ (ε.hom.app b (x.down.as ≫ jR))) (Rrep.toBase.naturality u)
          simpa using htmp
      _ = u.unop ≫ ((x.down.as ≫ jR) ≫ t) := by simp [hcellT]
      _ = pt (yoneda.obj U)
            (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj
              (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).snd) :=
          congrArg (fun w => u.unop ≫ w) hptsnd.symm
  have hnatfst : ((Rrep.naturality u).app
        ⟨⟨ε.hom.app b (x.down.as ≫ jR)⟩⟩).hom.fst =
      eqToHom h1fst := hdisc _ _
  have hnatsnd : ((Rrep.naturality u).app
        ⟨⟨ε.hom.app b (x.down.as ≫ jR)⟩⟩).hom.snd =
      eqToHom h1snd := hdisc _ _
  have hE1 : ((schemeStackMap g).app ⟨b'⟩).toFunctor.obj
        (((objFun b').obj
          (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
            (yoneda.obj R')).map u.toLoc).toFunctor.obj x)).fst) =
      (Rrep.objOf (Rrep.space.map u (ε.hom.app b (x.down.as ≫ jR)))).fst := by
    apply pt_injective (P := yoneda.obj U)
    calc pt (yoneda.obj U) (((schemeStackMap g).app ⟨b'⟩).toFunctor.obj
          (((objFun b').obj
            (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
              (yoneda.obj R')).map u.toLoc).toFunctor.obj x)).fst))
        = (u.unop ≫ x.down.as) ≫ s' ≫ g := rfl
      _ = u.unop ≫ ((x.down.as ≫ jR) ≫ s) := by
          simp only [Category.assoc, ← hjS]
      _ = pt (yoneda.obj U)
            (Rrep.objOf (Rrep.space.map u (ε.hom.app b (x.down.as ≫ jR)))).fst := by
          rw [h1fst]
          exact congrArg (fun w => u.unop ≫ w) hptfst.symm
  have hE2 : ((schemeStackMap g).app ⟨b'⟩).toFunctor.obj
        (((objFun b').obj
          (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
            (yoneda.obj R')).map u.toLoc).toFunctor.obj x)).snd) =
      (Rrep.objOf (Rrep.space.map u (ε.hom.app b (x.down.as ≫ jR)))).snd := by
    apply pt_injective (P := yoneda.obj U)
    calc pt (yoneda.obj U) (((schemeStackMap g).app ⟨b'⟩).toFunctor.obj
          (((objFun b').obj
            (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
              (yoneda.obj R')).map u.toLoc).toFunctor.obj x)).snd))
        = (u.unop ≫ x.down.as) ≫ t' ≫ g := rfl
      _ = u.unop ≫ ((x.down.as ≫ jR) ≫ t) := by
          simp only [Category.assoc, ← hjT]
      _ = pt (yoneda.obj U)
            (Rrep.objOf (Rrep.space.map u (ε.hom.app b (x.down.as ≫ jR)))).snd := by
          rw [h1snd]
          exact congrArg (fun w => u.unop ≫ w) hptsnd.symm
  have hN2 : (a.app ⟨b'⟩).toFunctor.map
        ((Rrep.naturality u).app ⟨⟨ε.hom.app b (x.down.as ≫ jR)⟩⟩).hom.fst ≫
      (TauCeti.Stack.twoFiberProduct.mapIso a a u
        ((Rrep.equiv b).obj ⟨⟨ε.hom.app b (x.down.as ≫ jR)⟩⟩)).hom =
    (Rrep.objOf (Rrep.space.map u (ε.hom.app b (x.down.as ≫ jR)))).iso.hom ≫
      (a.app ⟨b'⟩).toFunctor.map
        ((Rrep.naturality u).app ⟨⟨ε.hom.app b (x.down.as ≫ jR)⟩⟩).hom.snd :=
    ((Rrep.naturality u).app ⟨⟨ε.hom.app b (x.down.as ≫ jR)⟩⟩).hom.w
  have hN2 : (a.app ⟨b'⟩).toFunctor.map
        ((Rrep.naturality u).app ⟨⟨ε.hom.app b (x.down.as ≫ jR)⟩⟩).hom.fst ≫
      (TauCeti.Stack.twoFiberProduct.mapIso a a u
        ((Rrep.equiv b).obj ⟨⟨ε.hom.app b (x.down.as ≫ jR)⟩⟩)).hom =
    (Rrep.objOf (Rrep.space.map u (ε.hom.app b (x.down.as ≫ jR)))).iso.hom ≫
      (a.app ⟨b'⟩).toFunctor.map
        ((Rrep.naturality u).app ⟨⟨ε.hom.app b (x.down.as ≫ jR)⟩⟩).hom.snd :=
    ((Rrep.naturality u).app ⟨⟨ε.hom.app b (x.down.as ≫ jR)⟩⟩).hom.w
  rw [TauCeti.Stack.twoFiberProduct.mapIso_hom] at hN2
  simp only [hnatfst, hnatsnd] at hN2
  erw [eqToHom_map (a.app ⟨b'⟩).toFunctor h1fst,
    eqToHom_map (a.app ⟨b'⟩).toFunctor h1snd] at hN2
  erw [hobjFun_iso_hom,
    eqToHom_map ((schemeStackMap g).app ⟨b'⟩).toFunctor fstEq,
    eqToHom_map (a.app ⟨b'⟩).toFunctor
      (congrArg ((schemeStackMap g).app ⟨b'⟩).toFunctor.obj fstEq),
    eqToHom_map (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor ⋙
      (a.app ⟨b'⟩).toFunctor) (hfstEq b x),
    eqToHom_map (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor ⋙
      (a.app ⟨b'⟩).toFunctor) (hsndEq b x).symm,
    eqToHom_map ((schemeStackMap g).app ⟨b'⟩).toFunctor sndEq,
    eqToHom_map (a.app ⟨b'⟩).toFunctor
      (congrArg ((schemeStackMap g).app ⟨b'⟩).toFunctor.obj sndEq)]
  simp only [hεnat]
  try erw [eqToHom_trans_assoc]
  try erw [eqToHom_trans_assoc]
  try erw [eqToHom_trans_assoc]
  try erw [eqToHom_trans]
  erw [← eqToHom_trans (congrArg (a.app ⟨b'⟩).toFunctor.obj hE1)
      (congrArg (a.app ⟨b'⟩).toFunctor.obj h1fst),
    ← eqToHom_trans (congrArg (a.app ⟨b'⟩).toFunctor.obj h1snd).symm
      (congrArg (a.app ⟨b'⟩).toFunctor.obj hE2).symm]
  trans eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj hE1) ≫
      ((eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj h1fst) ≫
        (a.naturality u.toLoc).hom.toNatTrans.app
          (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).fst ≫
        (X.toSchPseudofunctor.map u.toLoc).toFunctor.map
          (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).iso.hom ≫
        (a.naturality u.toLoc).inv.toNatTrans.app
          (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).snd) ≫
      (eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj h1snd).symm ≫
        eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj hE2).symm))
  · simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_map] <;>
      try erw [eqToHom_trans] <;> rfl
  · exact (congrArg (fun t => eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj hE1) ≫ t ≫
      eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj h1snd).symm ≫
      eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj hE2).symm) hN2).trans (by
      simp only [hobjFun_iso_hom, eqToHom_map, eqToHom_trans, eqToHom_trans_assoc, Category.assoc,
        hεnat]
      try simp only [Category.assoc, eqToHom_trans, eqToHom_map]
      try erw [Category.assoc]
      try erw [Category.assoc]
      try erw [Category.assoc]
      try erw [eqToHom_trans]
      try erw [eqToHom_trans]
      have key : ∀ {w₁ w₂ : Rrep.space.obj b'} (h : w₁ = w₂)
          (hf : ((schemeStackMap g).app ⟨b'⟩).toFunctor.obj ((objFun b').obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R')).map u.toLoc).toFunctor.obj x)).fst = (Rrep.objOf w₁).fst)
          (hs : (Rrep.objOf w₁).snd = ((schemeStackMap g).app ⟨b'⟩).toFunctor.obj ((objFun b').obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R')).map u.toLoc).toFunctor.obj x)).snd)
          (hf' : (⟨⟨(((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R')).map u.toLoc).toFunctor.obj x).down.as ≫ s' ≫ g⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨b'⟩) = (Rrep.objOf w₂).fst)
          (hs' : (⟨⟨(((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R')).map u.toLoc).toFunctor.obj x).down.as ≫ t' ≫ g⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨b'⟩) = (Rrep.objOf w₂).snd),
          eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj hf) ≫ (Rrep.objOf w₁).iso.hom ≫ eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj hs) =
          eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj hf') ≫ (((Rrep.objOf w₂).iso.hom ≫ eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj hs').symm) ≫ eqToHom (congrArg (((schemeStackMap g).vcomp a).app ⟨b'⟩).toFunctor.obj sndEq)) := by
        intro w₁ w₂ h hf hs hf' hs'
        subst h
        erw [Category.assoc (Rrep.objOf w₁).iso.hom
          (eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj hs').symm)
          (eqToHom (congrArg (((schemeStackMap g).vcomp a).app ⟨b'⟩).toFunctor.obj sndEq))]
        erw [eqToHom_trans]
        congr 1
      exact key hεnat.symm hE1 (h1snd.trans (h1snd.symm.trans hE2.symm))
        (hfstEq b' (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R')).map u.toLoc).toFunctor.obj x))
        (hsndEq b' (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R')).map u.toLoc).toFunctor.obj x)))

/-- For a flat, locally of finite presentation `g : U' ⟶ U`, the self 2-fibre product of the composite
`h_U' ⟶ X` has a representation `R'rep` represented by a scheme `R'` with flat, locally
finitely presented projections `s', t' : R' ⟶ U'`, a morphism `jR : R' ⟶ R` compatible
with `s, t` and `g`, and a groupoid structure on `R'` with source `s'` and target `t'`
whose unit, inverse and composition transport along `jR` to those of the groupoid
structure on `R`, and which is the canonical groupoid structure for `R'rep` when `G`
is the canonical groupoid structure for `Rrep`; moreover `R'` is the pullback
`U' ×_U R ×_U U'`. -/
@[blueprint "finite_inertia_slice_splitting_restrict"]
theorem finiteInertia_sliceSplittingRestrict (X : StackInGroupoids.{u})
    (U : Scheme.{u})
    (a : StackInGroupoids.Hom (schemeStack U) X)
    (Rrep : SpaceRep a a) (R : Scheme.{u}) (ε : yoneda.obj R ≅ Rrep.space)
    (s t : R ⟶ U)
    (hεs : ε.hom ≫ Rrep.toSource = yoneda.map s)
    (hεt : ε.hom ≫ Rrep.toBase = yoneda.map t)
    (hsflat : Flat s) (htflat : Flat t)
    (hslfp : LocallyOfFinitePresentation s) (htlfp : LocallyOfFinitePresentation t)
    (G : AffineSchemeGroupoid U R) (hGs : G.source = s) (hGt : G.target = t)
    (hmatchG : SpaceRepGroupoidMatch Rrep ε G)
    (U' : Scheme.{u}) (g : U' ⟶ U) (hgflat : Flat g)
    (hglfp : LocallyOfFinitePresentation g) :
    ∃ (R'rep : SpaceRep ((schemeStackMap g).vcomp a) ((schemeStackMap g).vcomp a))
      (R' : Scheme.{u}) (ε' : yoneda.obj R' ≅ R'rep.space) (s' t' : R' ⟶ U')
      (jR : R' ⟶ R) (hjS : jR ≫ s = s' ≫ g) (hjT : jR ≫ t = t' ≫ g)
      (GR' : AffineSchemeGroupoid U' R') (hGRs : GR'.source = s')
      (hGRt : GR'.target = t'),
      ε'.hom ≫ R'rep.toSource = yoneda.map s' ∧
      ε'.hom ≫ R'rep.toBase = yoneda.map t' ∧
      SpaceRepGroupoidMatch R'rep ε' GR' ∧
      Flat s' ∧ Flat t' ∧ LocallyOfFinitePresentation s' ∧
      LocallyOfFinitePresentation t' ∧
      GR'.unit ≫ jR = g ≫ G.unit ∧
      GR'.inverse ≫ jR = jR ≫ G.inverse ∧
      (∀ {T : Scheme.{u}} (p q : T ⟶ R') (h : p ≫ GR'.target = q ≫ GR'.source),
        pullback.lift (p ≫ jR) (q ≫ jR)
            (by simpa only [Category.assoc, hGt, hGs, hjT, hjS, ← hGRt, ← hGRs] using
              congrArg (· ≫ g) h) ≫ G.composition =
          pullback.lift p q h ≫ GR'.composition ≫ jR) ∧
      (∀ {T : Scheme.{u}} (a₁ : T ⟶ U') (b : T ⟶ R) (c : T ⟶ U')
        (hab : a₁ ≫ g = b ≫ s) (hbc : b ≫ t = c ≫ g),
        ∃! m : T ⟶ R', m ≫ s' = a₁ ∧ m ≫ t' = c ∧ m ≫ jR = b) := by
  classical
  let R' : Scheme.{u} := pullback (pullback.snd g s ≫ t) g
  let s' : R' ⟶ U' := pullback.fst (pullback.snd g s ≫ t) g ≫ pullback.fst g s
  let jR : R' ⟶ R := pullback.fst (pullback.snd g s ≫ t) g ≫ pullback.snd g s
  let t' : R' ⟶ U' := pullback.snd (pullback.snd g s ≫ t) g
  have hjS : jR ≫ s = s' ≫ g := by
    have h1 : pullback.fst g s ≫ g = pullback.snd g s ≫ s := pullback.condition
    simp only [jR, s', Category.assoc]
    rw [← h1]
  have hjT : jR ≫ t = t' ≫ g := by
    have h2 : pullback.fst (pullback.snd g s ≫ t) g ≫ (pullback.snd g s ≫ t) =
        pullback.snd (pullback.snd g s ≫ t) g ≫ g := pullback.condition
    simp only [jR, t', ← Category.assoc]
    exact h2
  let liftR' : ∀ {T : Scheme.{u}} (a₁ : T ⟶ U') (b : T ⟶ R) (c : T ⟶ U'),
      a₁ ≫ g = b ≫ s → b ≫ t = c ≫ g → (T ⟶ R') := fun a₁ b c h1 h2 =>
    pullback.lift (pullback.lift a₁ b h1) c (by
      rw [pullback.lift_snd_assoc]; exact h2)
  have liftR'_s' : ∀ {T : Scheme.{u}} (a₁ : T ⟶ U') (b : T ⟶ R) (c : T ⟶ U')
      (h1 : a₁ ≫ g = b ≫ s) (h2 : b ≫ t = c ≫ g), liftR' a₁ b c h1 h2 ≫ s' = a₁ := by
    intro T a₁ b c h1 h2
    simp only [liftR', s', pullback.lift_fst_assoc, pullback.lift_fst]
  have liftR'_t' : ∀ {T : Scheme.{u}} (a₁ : T ⟶ U') (b : T ⟶ R) (c : T ⟶ U')
      (h1 : a₁ ≫ g = b ≫ s) (h2 : b ≫ t = c ≫ g), liftR' a₁ b c h1 h2 ≫ t' = c := by
    intro T a₁ b c h1 h2
    simp only [liftR', t', pullback.lift_snd]
  have liftR'_jR : ∀ {T : Scheme.{u}} (a₁ : T ⟶ U') (b : T ⟶ R) (c : T ⟶ U')
      (h1 : a₁ ≫ g = b ≫ s) (h2 : b ≫ t = c ≫ g), liftR' a₁ b c h1 h2 ≫ jR = b := by
    intro T a₁ b c h1 h2
    simp only [liftR', jR, pullback.lift_fst_assoc, pullback.lift_snd]
  have hR'pull : ∀ {T : Scheme.{u}} (a₁ : T ⟶ U') (b : T ⟶ R) (c : T ⟶ U')
      (hab : a₁ ≫ g = b ≫ s) (hbc : b ≫ t = c ≫ g),
      ∃! m : T ⟶ R', m ≫ s' = a₁ ∧ m ≫ t' = c ∧ m ≫ jR = b := by
    intro T a₁ b c hab hbc
    refine ⟨liftR' a₁ b c hab hbc,
      ⟨liftR'_s' a₁ b c hab hbc, liftR'_t' a₁ b c hab hbc, liftR'_jR a₁ b c hab hbc⟩, ?_⟩
    intro m hm
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [s', Category.assoc]
        rw [hm.1, liftR'_s' a₁ b c hab hbc]
      · simp only [jR, Category.assoc]
        rw [hm.2.2, liftR'_jR a₁ b c hab hbc]
    · show m ≫ t' = liftR' a₁ b c hab hbc ≫ t'
      rw [hm.2.1, liftR'_t' a₁ b c hab hbc]
  have hR'ext : ∀ {T : Scheme.{u}} {m n : T ⟶ R'},
      m ≫ s' = n ≫ s' → m ≫ t' = n ≫ t' → m ≫ jR = n ≫ jR → m = n := by
    intro T m n h1 h2 h3
    exact (hR'pull (n ≫ s') (n ≫ jR) (n ≫ t')
      (by simp only [Category.assoc, ← hjS])
      (by simp only [Category.assoc, ← hjT])).unique
      ⟨h1, h2, h3⟩ ⟨rfl, rfl, rfl⟩
  haveI : Flat s := hsflat
  haveI : Flat t := htflat
  haveI : Flat g := hgflat
  haveI : LocallyOfFinitePresentation s := hslfp
  haveI : LocallyOfFinitePresentation t := htlfp
  haveI : LocallyOfFinitePresentation g := hglfp
  have hs'flat : Flat s' := by
    show Flat (pullback.fst (pullback.snd g s ≫ t) g ≫ pullback.fst g s)
    infer_instance
  have ht'flat : Flat t' := by
    show Flat (pullback.snd (pullback.snd g s ≫ t) g)
    infer_instance
  have hs'lfp : LocallyOfFinitePresentation s' := by
    show LocallyOfFinitePresentation (pullback.fst (pullback.snd g s ≫ t) g ≫ pullback.fst g s)
    infer_instance
  have ht'lfp : LocallyOfFinitePresentation t' := by
    show LocallyOfFinitePresentation (pullback.snd (pullback.snd g s ≫ t) g)
    infer_instance
  have hunit1 : (𝟙 U') ≫ g = (g ≫ G.unit) ≫ s := by
    simp [Category.assoc, ← hGs, G.unit_source]
  have hunit2 : (g ≫ G.unit) ≫ t = (𝟙 U') ≫ g := by
    simp [Category.assoc, ← hGt, G.unit_target]
  let unit' : U' ⟶ R' := liftR' (𝟙 U') (g ≫ G.unit) (𝟙 U') hunit1 hunit2
  have hinv1 : t' ≫ g = (jR ≫ G.inverse) ≫ s := by
    simp only [Category.assoc, ← hjT, ← hGs, G.inverse_source, ← hGt]
  have hinv2 : (jR ≫ G.inverse) ≫ t = s' ≫ g := by
    simp only [Category.assoc, ← hjS, ← hGt, G.inverse_target, ← hGs]
  let inverse' : R' ⟶ R' := liftR' t' (jR ≫ G.inverse) s' hinv1 hinv2
  have hcompG : (pullback.fst t' s' ≫ jR) ≫ G.target =
      (pullback.snd t' s' ≫ jR) ≫ G.source := by
    simpa only [Category.assoc, hGt, hGs, hjT, hjS] using
      congrArg (· ≫ g) (pullback.condition (f := t') (g := s'))
  let compG' : pullback t' s' ⟶ R :=
    pullback.lift (pullback.fst t' s' ≫ jR) (pullback.snd t' s' ≫ jR) hcompG ≫
      G.composition
  have hcomp1 : (pullback.fst t' s' ≫ s') ≫ g = compG' ≫ s := by
    simp only [compG', Category.assoc, ← hjS, pullback.lift_fst_assoc, ← hGs,
      G.composition_source]
  have hcomp2 : compG' ≫ t = (pullback.snd t' s' ≫ t') ≫ g := by
    simp only [compG', Category.assoc, ← hjT, pullback.lift_snd_assoc, ← hGt,
      G.composition_target]
  let comp' : pullback t' s' ⟶ R' :=
    liftR' (pullback.fst t' s' ≫ s') compG' (pullback.snd t' s' ≫ t') hcomp1 hcomp2
  have hunit'_s' : unit' ≫ s' = 𝟙 U' :=
    liftR'_s' (𝟙 U') (g ≫ G.unit) (𝟙 U') hunit1 hunit2
  have hunit'_t' : unit' ≫ t' = 𝟙 U' :=
    liftR'_t' (𝟙 U') (g ≫ G.unit) (𝟙 U') hunit1 hunit2
  have hunit'_jR : unit' ≫ jR = g ≫ G.unit :=
    liftR'_jR (𝟙 U') (g ≫ G.unit) (𝟙 U') hunit1 hunit2
  have hinv'_s' : inverse' ≫ s' = t' :=
    liftR'_s' t' (jR ≫ G.inverse) s' hinv1 hinv2
  have hinv'_t' : inverse' ≫ t' = s' :=
    liftR'_t' t' (jR ≫ G.inverse) s' hinv1 hinv2
  have hinv'_jR : inverse' ≫ jR = jR ≫ G.inverse :=
    liftR'_jR t' (jR ≫ G.inverse) s' hinv1 hinv2
  have hcomp'_s' : comp' ≫ s' = pullback.fst t' s' ≫ s' :=
    liftR'_s' (pullback.fst t' s' ≫ s') compG' (pullback.snd t' s' ≫ t') hcomp1 hcomp2
  have hcomp'_t' : comp' ≫ t' = pullback.snd t' s' ≫ t' :=
    liftR'_t' (pullback.fst t' s' ≫ s') compG' (pullback.snd t' s' ≫ t') hcomp1 hcomp2
  have hcomp'_jR : comp' ≫ jR = compG' :=
    liftR'_jR (pullback.fst t' s' ≫ s') compG' (pullback.snd t' s' ≫ t') hcomp1 hcomp2
  have hl_of : ∀ {T : Scheme.{u}} (l : T ⟶ pullback t' s'),
      (l ≫ pullback.fst t' s' ≫ jR) ≫ G.target =
        (l ≫ pullback.snd t' s' ≫ jR) ≫ G.source := by
    intro T l
    simpa only [Category.assoc, hGt, hGs, hjT, hjS] using
      congrArg (fun w => (l ≫ w) ≫ g) (pullback.condition (f := t') (g := s'))
  have hcomp'_jR_apply : ∀ {T : Scheme.{u}} (l : T ⟶ pullback t' s'),
      l ≫ comp' ≫ jR =
        pullback.lift (l ≫ pullback.fst t' s' ≫ jR) (l ≫ pullback.snd t' s' ≫ jR)
          (hl_of l) ≫
          G.composition := by
    intro T l
    rw [hcomp'_jR]
    show l ≫ compG' = _
    show l ≫ (pullback.lift (pullback.fst t' s' ≫ jR)
      (pullback.snd t' s' ≫ jR) hcompG ≫ G.composition) = _
    rw [← Category.assoc]
    congr 1
    apply pullback.hom_ext <;>
      simp only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd_assoc,
        pullback.lift_fst, pullback.lift_snd]
  let GR' : AffineSchemeGroupoid U' R' :=
    { source := s'
      target := t'
      unit := unit'
      inverse := inverse'
      composition := comp'
      unit_source := hunit'_s'
      unit_target := hunit'_t'
      inverse_source := hinv'_s'
      inverse_target := hinv'_t'
      composition_source := hcomp'_s'
      composition_target := hcomp'_t'
      left_unit := by
        intro T f
        apply hR'ext
        · rw [Category.assoc, hcomp'_s', pullback.lift_fst_assoc]
          simp only [Category.assoc, hunit'_s', Category.comp_id]
        · rw [Category.assoc, hcomp'_t', pullback.lift_snd_assoc]
        · rw [Category.assoc, hcomp'_jR_apply]
          convert G.left_unit (f ≫ jR) using 1 <;>
            simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
              pullback.lift_fst_assoc, pullback.lift_snd_assoc, hunit'_jR]
          have hfst : f ≫ s' ≫ g ≫ G.unit = f ≫ jR ≫ G.source ≫ G.unit := by
            simpa only [Category.assoc, ← hGs] using
              congrArg (fun w => f ≫ w ≫ G.unit) hjS.symm
          congr 2
      right_unit := by
        intro T f
        apply hR'ext
        · rw [Category.assoc, hcomp'_s', pullback.lift_fst_assoc]
        · rw [Category.assoc, hcomp'_t', pullback.lift_snd_assoc]
          simp only [Category.assoc, hunit'_t', Category.comp_id]
        · rw [Category.assoc, hcomp'_jR_apply]
          convert G.right_unit (f ≫ jR) using 1 <;>
            simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
              pullback.lift_fst_assoc, pullback.lift_snd_assoc, hunit'_jR]
          have hsnd : f ≫ t' ≫ g ≫ G.unit = f ≫ jR ≫ G.target ≫ G.unit := by
            simpa only [Category.assoc, ← hGt] using
              congrArg (fun w => f ≫ w ≫ G.unit) hjT.symm
          congr 2
      left_inverse := by
        intro T f
        apply hR'ext
        · rw [Category.assoc, hcomp'_s', pullback.lift_fst_assoc]
          simp only [Category.assoc, hunit'_s', Category.comp_id]
        · rw [Category.assoc, hcomp'_t', pullback.lift_snd_assoc]
          simp only [Category.assoc, hinv'_t', hunit'_t', Category.comp_id]
        · rw [Category.assoc, hcomp'_jR_apply]
          convert G.left_inverse (f ≫ jR) using 1 <;>
            simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
              pullback.lift_fst_assoc, pullback.lift_snd_assoc, hinv'_jR, hunit'_jR]
          simpa only [Category.assoc, ← hGs] using
            congrArg (fun w => f ≫ w ≫ G.unit) hjS.symm
      right_inverse := by
        intro T f
        apply hR'ext
        · rw [Category.assoc, hcomp'_s', pullback.lift_fst_assoc]
          simp only [Category.assoc, hinv'_s', hunit'_s', Category.comp_id]
        · rw [Category.assoc, hcomp'_t', pullback.lift_snd_assoc]
          simp only [Category.assoc, hunit'_t', Category.comp_id]
        · rw [Category.assoc, hcomp'_jR_apply]
          convert G.right_inverse (f ≫ jR) using 1 <;>
            simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
              pullback.lift_fst_assoc, pullback.lift_snd_assoc, hinv'_jR, hunit'_jR]
          simpa only [Category.assoc, ← hGt] using
            congrArg (fun w => f ≫ w ≫ G.unit) hjT.symm
      associativity := by
        intro T f g' h hfg hgh
        apply hR'ext
        · simp only [Category.assoc, hcomp'_s', pullback.lift_fst_assoc]
        · simp only [Category.assoc, hcomp'_t', pullback.lift_snd_assoc]
        · have hfg' : (f ≫ jR) ≫ G.target = (g' ≫ jR) ≫ G.source := by
            simpa only [Category.assoc, hGt, hGs, hjT, hjS] using congrArg (· ≫ g) hfg
          have hgh' : (g' ≫ jR) ≫ G.target = (h ≫ jR) ≫ G.source := by
            simpa only [Category.assoc, hGt, hGs, hjT, hjS] using congrArg (· ≫ g) hgh
          simp only [Category.assoc, hcomp'_jR_apply, pullback.lift_fst_assoc,
            pullback.lift_snd_assoc]
          exact G.associativity (f ≫ jR) (g' ≫ jR) (h ≫ jR) hfg' hgh' }
  let cleg := (schemeStackMap g).vcomp a
  have hdisc : ∀ {W : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩} (f g : x ⟶ y), f = g :=
    fun f g => schemeStack_hom_unique f g
  let objFun : ∀ (b : Scheme.{u}ᵒᵖ),
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R')).obj ⟨b⟩ ⥤
        CategoricalPullback (cleg.app ⟨b⟩).toFunctor (cleg.app ⟨b⟩).toFunctor := naturality_w_objFun hεs hεt hjS hjT

  have hfstEq : ∀ (b : Scheme.{u}ᵒᵖ)
      (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R')).obj ⟨b⟩),
      (⟨⟨x.down.as ≫ s' ≫ g⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩) =
        (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).fst := by
    intro b x
    have keyS : Rrep.toSource.app b (ε.hom.app b (x.down.as ≫ jR)) =
        x.down.as ≫ jR ≫ s := by
      have htmp := congrArg (fun τ => τ.app b (x.down.as ≫ jR)) hεs
      simpa using htmp
    have hptS : x.down.as ≫ s' ≫ g =
        pt (yoneda.obj U) (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).fst := by
      calc x.down.as ≫ s' ≫ g = x.down.as ≫ jR ≫ s := by rw [← hjS]
        _ = Rrep.toSource.app b (ε.hom.app b (x.down.as ≫ jR)) := keyS.symm
        _ = pt (yoneda.obj U) (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).fst := by
              rw [SpaceRep.toSource_app]
              rfl
    apply pt_injective (P := yoneda.obj U)
    exact hptS
  have hsndEq : ∀ (b : Scheme.{u}ᵒᵖ)
      (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R')).obj ⟨b⟩),
      (⟨⟨x.down.as ≫ t' ≫ g⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩) =
        (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).snd := by
    intro b x
    have keyT : Rrep.toBase.app b (ε.hom.app b (x.down.as ≫ jR)) =
        x.down.as ≫ jR ≫ t := by
      have htmp := congrArg (fun τ => τ.app b (x.down.as ≫ jR)) hεt
      simpa using htmp
    have hptT : x.down.as ≫ t' ≫ g =
        pt (yoneda.obj U) (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).snd := by
      calc x.down.as ≫ t' ≫ g = x.down.as ≫ jR ≫ t := by rw [← hjT]
        _ = Rrep.toBase.app b (ε.hom.app b (x.down.as ≫ jR)) := keyT.symm
        _ = pt (yoneda.obj U) (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).snd := by
              rw [SpaceRep.toBase_app]
              rfl
    apply pt_injective (P := yoneda.obj U)
    exact hptT
  have hobjFun_iso_hom : ∀ (b : Scheme.{u}ᵒᵖ)
      (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R')).obj ⟨b⟩),
      ((objFun b).obj x).iso.hom =
        eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj (hfstEq b x)) ≫
          (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).iso.hom ≫
            eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj (hsndEq b x)).symm := by
    intro b x
    rfl
  have hobjFun_fst : ∀ (b : Scheme.{u}ᵒᵖ)
      (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R')).obj ⟨b⟩),
      ((objFun b).obj x).fst =
        (⟨⟨x.down.as ≫ s'⟩⟩ : (schemeStack U').toSchPseudofunctor.obj ⟨b⟩) :=
    fun b x => rfl
  have hobjFun_snd : ∀ (b : Scheme.{u}ᵒᵖ)
      (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R')).obj ⟨b⟩),
      ((objFun b).obj x).snd =
        (⟨⟨x.down.as ≫ t'⟩⟩ : (schemeStack U').toSchPseudofunctor.obj ⟨b⟩) :=
    fun b x => rfl
  let Rrep' : SpaceRep cleg cleg :=
    { space := yoneda.obj R'
      isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj R'
      equiv := objFun
      isEquivalence := fun b => {
        faithful := by
          refine ⟨fun {x y} f g' _ => ?_⟩
          obtain ⟨x⟩ := x
          obtain ⟨x⟩ := x
          obtain ⟨y⟩ := y
          obtain ⟨y⟩ := y
          obtain ⟨f⟩ := f
          obtain ⟨g'⟩ := g'
          congr
        full := by
          refine ⟨fun {x y} h => ?_⟩
          have hs'eq : x.down.as ≫ s' = y.down.as ≫ s' :=
            hom_eq (yoneda.obj U') h.fst
          have ht'eq : x.down.as ≫ t' = y.down.as ≫ t' :=
            hom_eq (yoneda.obj U') h.snd
          have hmapfst : (cleg.app ⟨b⟩).toFunctor.map h.fst =
              eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj
                (congrArg (fun w => (⟨⟨w ≫ g⟩⟩ :
                  (schemeStack U).toSchPseudofunctor.obj ⟨b⟩)) hs'eq)) := by
            have h1 : ((schemeStackMap g).app ⟨b⟩).toFunctor.map h.fst =
                eqToHom (congrArg (fun w => (⟨⟨w ≫ g⟩⟩ :
                  (schemeStack U).toSchPseudofunctor.obj ⟨b⟩)) hs'eq) :=
              hdisc _ _
            show (a.app ⟨b⟩).toFunctor.map
              (((schemeStackMap g).app ⟨b⟩).toFunctor.map h.fst) = _
            rw [h1]
            exact eqToHom_map _ _
          have hmapsnd : (cleg.app ⟨b⟩).toFunctor.map h.snd =
              eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj
                (congrArg (fun w => (⟨⟨w ≫ g⟩⟩ :
                  (schemeStack U).toSchPseudofunctor.obj ⟨b⟩)) ht'eq)) := by
            have h1 : ((schemeStackMap g).app ⟨b⟩).toFunctor.map h.snd =
                eqToHom (congrArg (fun w => (⟨⟨w ≫ g⟩⟩ :
                  (schemeStack U).toSchPseudofunctor.obj ⟨b⟩)) ht'eq) :=
              hdisc _ _
            show (a.app ⟨b⟩).toFunctor.map
              (((schemeStackMap g).app ⟨b⟩).toFunctor.map h.snd) = _
            rw [h1]
            exact eqToHom_map _ _
          have hjReq : ε.hom.app b (x.down.as ≫ jR) =
              ε.hom.app b (y.down.as ≫ jR) := by
            have hw := h.w
            rw [hobjFun_iso_hom, hobjFun_iso_hom, hmapfst, hmapsnd] at hw
            simp only [Category.assoc, eqToHom_trans] at hw
            let chain1 : (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).fst =
                (Rrep.objOf (ε.hom.app b (y.down.as ≫ jR))).fst :=
              (hfstEq b x).symm.trans
                ((congrArg (fun w => (⟨⟨w ≫ g⟩⟩ :
                  (schemeStack U).toSchPseudofunctor.obj ⟨b⟩)) hs'eq).trans
                  (hfstEq b y))
            let chain2 : (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).snd =
                (Rrep.objOf (ε.hom.app b (y.down.as ≫ jR))).snd :=
              (hsndEq b x).symm.trans
                ((congrArg (fun w => (⟨⟨w ≫ g⟩⟩ :
                  (schemeStack U).toSchPseudofunctor.obj ⟨b⟩)) ht'eq).trans
                  (hsndEq b y))
            have hw' : (a.app ⟨b⟩).toFunctor.map (eqToIso chain1).hom ≫
                  (Rrep.objOf (ε.hom.app b (y.down.as ≫ jR))).iso.hom =
                (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).iso.hom ≫
                  (a.app ⟨b⟩).toFunctor.map (eqToIso chain2).hom := by
              have step1 : (a.app ⟨b⟩).toFunctor.map (eqToIso chain1).hom =
                  eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj chain1) :=
                eqToHom_map (a.app ⟨b⟩).toFunctor chain1
              have step2 : (a.app ⟨b⟩).toFunctor.map (eqToIso chain2).hom =
                  eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj chain2) :=
                eqToHom_map (a.app ⟨b⟩).toFunctor chain2
              rw [step1, step2]
              apply (cancel_epi
                (eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj (hfstEq b x)))).mp
              apply (cancel_mono
                (eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj (hsndEq b y)).symm)).mp
              trans eqToHom ((congrArg (a.app ⟨b⟩).toFunctor.obj (hfstEq b x)).trans
                    (congrArg (a.app ⟨b⟩).toFunctor.obj chain1)) ≫
                  (Rrep.objOf (ε.hom.app b (y.down.as ≫ jR))).iso.hom ≫
                  eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj (hsndEq b y)).symm
              · simp only [Category.assoc, eqToHom_trans_assoc]
              trans eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj (hfstEq b x)) ≫
                  (Rrep.objOf (ε.hom.app b (x.down.as ≫ jR))).iso.hom ≫
                  eqToHom ((congrArg (a.app ⟨b⟩).toFunctor.obj (hsndEq b x)).symm.trans
                    (congrArg (a.app ⟨b⟩).toFunctor.obj
                      (congrArg (fun w => (⟨⟨w ≫ g⟩⟩ :
                        (schemeStack U).toSchPseudofunctor.obj ⟨b⟩)) ht'eq)))
              · exact ((eqToHom_trans_assoc _ _ _).symm.trans hw).trans
                  ((Category.assoc _ _ _).trans
                    (congrArg _ ((Category.assoc _ _ _).trans
                      (congrArg _ (eqToHom_trans _ _)))))
              · simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
            have hkIso : Rrep.objOf (ε.hom.app b (x.down.as ≫ jR)) ≅
                Rrep.objOf (ε.hom.app b (y.down.as ≫ jR)) :=
              CategoricalPullback.mkIso (eqToIso chain1) (eqToIso chain2) hw'
            have hpt := (Rrep.pointOf_eq_iff).mpr ⟨hkIso⟩
            rwa [Rrep.pointOf_objOf, Rrep.pointOf_objOf] at hpt
          have hjR_eq : x.down.as ≫ jR = y.down.as ≫ jR := by
            have htmp := congrArg (ε.inv.app b) hjReq
            simpa using htmp
          have hm : x.down.as = y.down.as := hR'ext hs'eq ht'eq hjR_eq
          have hxy : x = y := by
            obtain ⟨x⟩ := x
            obtain ⟨x⟩ := x
            obtain ⟨y⟩ := y
            obtain ⟨y⟩ := y
            exact congrArg (fun w => (⟨⟨w⟩⟩ :
              (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
                (yoneda.obj R')).obj ⟨b⟩)) hm
          exact ⟨eqToHom hxy, by
            apply CategoricalPullback.hom_ext <;> apply hdisc⟩
        essSurj := by
          refine ⟨fun {z} => ?_⟩
          let u1 : b.unop ⟶ U' := pt (yoneda.obj U') z.fst
          let u2 : b.unop ⟶ U' := pt (yoneda.obj U') z.snd
          have hzfst : z.fst =
              (⟨⟨u1⟩⟩ : (schemeStack U').toSchPseudofunctor.obj ⟨b⟩) := by
            apply pt_injective (P := yoneda.obj U')
            rfl
          have hzsd : z.snd =
              (⟨⟨u2⟩⟩ : (schemeStack U').toSchPseudofunctor.obj ⟨b⟩) := by
            apply pt_injective (P := yoneda.obj U')
            rfl
          let za : CategoricalPullback (a.app ⟨b⟩).toFunctor
              (a.app ⟨b⟩).toFunctor :=
            ⟨⟨⟨u1 ≫ g⟩⟩, ⟨⟨u2 ≫ g⟩⟩, z.iso⟩
          letI := Rrep.isEquivalence b
          let eIso : Rrep.objOf (Rrep.pointOf za) ≅ za :=
            (Rrep.equiv b).asEquivalence.counitIso.app za
          let rmor : b.unop ⟶ R := ε.inv.app b (Rrep.pointOf za)
          have hεrmor : ε.hom.app b rmor = Rrep.pointOf za := by
            show ε.hom.app b (ε.inv.app b (Rrep.pointOf za)) = Rrep.pointOf za
            have htmp := congrArg (fun τ => τ.app b (Rrep.pointOf za)) ε.inv_hom_id
            simpa using htmp
          have hrmorS : rmor ≫ s = u1 ≫ g := by
            have key : Rrep.toSource.app b (ε.hom.app b rmor) = rmor ≫ s := by
              have htmp := congrArg (fun τ => τ.app b rmor) hεs
              simpa using htmp
            rw [hεrmor] at key
            have hptfst : pt (yoneda.obj U) (Rrep.objOf (Rrep.pointOf za)).fst =
                u1 ≫ g := hom_eq (yoneda.obj U) eIso.hom.fst
            rw [SpaceRep.toSource_app] at key
            rw [← key]
            exact hptfst
          have hrmorT : rmor ≫ t = u2 ≫ g := by
            have key : Rrep.toBase.app b (ε.hom.app b rmor) = rmor ≫ t := by
              have htmp := congrArg (fun τ => τ.app b rmor) hεt
              simpa using htmp
            rw [hεrmor] at key
            have hptsnd : pt (yoneda.obj U) (Rrep.objOf (Rrep.pointOf za)).snd =
                u2 ≫ g := hom_eq (yoneda.obj U) eIso.hom.snd
            rw [SpaceRep.toBase_app] at key
            rw [← key]
            exact hptsnd
          let m : b.unop ⟶ R' := liftR' u1 rmor u2 hrmorS.symm hrmorT
          have hmS : m ≫ s' = u1 := liftR'_s' u1 rmor u2 hrmorS.symm hrmorT
          have hmT : m ≫ t' = u2 := liftR'_t' u1 rmor u2 hrmorS.symm hrmorT
          have hmR : m ≫ jR = rmor := liftR'_jR u1 rmor u2 hrmorS.symm hrmorT
          let x0 : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
              (yoneda.obj R')).obj ⟨b⟩ := ⟨⟨m⟩⟩
          have hεm0 : ε.hom.app b (x0.down.as ≫ jR) = Rrep.pointOf za := by
            show ε.hom.app b (m ≫ jR) = Rrep.pointOf za
            rw [hmR]
            exact hεrmor
          have hfstobj : ((objFun b).obj x0).fst = z.fst := by
            rw [hobjFun_fst]
            show (⟨⟨m ≫ s'⟩⟩ : (schemeStack U').toSchPseudofunctor.obj ⟨b⟩) = z.fst
            rw [hmS, hzfst]
          have hsndobj : ((objFun b).obj x0).snd = z.snd := by
            rw [hobjFun_snd]
            show (⟨⟨m ≫ t'⟩⟩ : (schemeStack U').toSchPseudofunctor.obj ⟨b⟩) = z.snd
            rw [hmT, hzsd]
          have hw' : (cleg.app ⟨b⟩).toFunctor.map (eqToIso hfstobj).hom ≫ z.iso.hom =
              ((objFun b).obj x0).iso.hom ≫
                (cleg.app ⟨b⟩).toFunctor.map (eqToIso hsndobj).hom := by
            rw [hobjFun_iso_hom]
            have stepF : (cleg.app ⟨b⟩).toFunctor.map (eqToIso hfstobj).hom =
                eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj
                  (congrArg ((schemeStackMap g).app ⟨b⟩).toFunctor.obj hfstobj)) := by
              have h1 : ((schemeStackMap g).app ⟨b⟩).toFunctor.map
                    (eqToHom hfstobj) =
                  eqToHom (congrArg ((schemeStackMap g).app ⟨b⟩).toFunctor.obj
                    hfstobj) := eqToHom_map _ _
              have h2 : (a.app ⟨b⟩).toFunctor.map
                    (eqToHom (congrArg ((schemeStackMap g).app ⟨b⟩).toFunctor.obj
                      hfstobj)) =
                  eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj
                    (congrArg ((schemeStackMap g).app ⟨b⟩).toFunctor.obj
                      hfstobj)) := eqToHom_map _ _
              exact (congrArg (a.app ⟨b⟩).toFunctor.map h1).trans h2
            have stepR : (cleg.app ⟨b⟩).toFunctor.map (eqToIso hsndobj).hom =
                eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj
                  (congrArg ((schemeStackMap g).app ⟨b⟩).toFunctor.obj hsndobj)) := by
              have h1 : ((schemeStackMap g).app ⟨b⟩).toFunctor.map
                    (eqToHom hsndobj) =
                  eqToHom (congrArg ((schemeStackMap g).app ⟨b⟩).toFunctor.obj
                    hsndobj) := eqToHom_map _ _
              have h2 : (a.app ⟨b⟩).toFunctor.map
                    (eqToHom (congrArg ((schemeStackMap g).app ⟨b⟩).toFunctor.obj
                      hsndobj)) =
                  eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj
                    (congrArg ((schemeStackMap g).app ⟨b⟩).toFunctor.obj
                      hsndobj)) := eqToHom_map _ _
              exact (congrArg (a.app ⟨b⟩).toFunctor.map h1).trans h2
            rw [stepF, stepR]
            let eIso2 : Rrep.objOf (ε.hom.app b (x0.down.as ≫ jR)) ≅ za :=
              eqToIso (congrArg Rrep.objOf hεm0) ≪≫ eIso
            have stepF2 : (a.app ⟨b⟩).toFunctor.map eIso2.hom.fst =
                eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj
                  ((hfstEq b x0).symm.trans
                    (congrArg ((schemeStackMap g).app ⟨b⟩).toFunctor.obj
                      hfstobj))) := by
              rw [show eIso2.hom.fst =
                eqToHom ((hfstEq b x0).symm.trans
                  (congrArg ((schemeStackMap g).app ⟨b⟩).toFunctor.obj
                    hfstobj)) from hdisc _ _]
              exact eqToHom_map _ _
            have stepR2 : (a.app ⟨b⟩).toFunctor.map eIso2.hom.snd =
                eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj
                  ((hsndEq b x0).symm.trans
                    (congrArg ((schemeStackMap g).app ⟨b⟩).toFunctor.obj
                      hsndobj))) := by
              rw [show eIso2.hom.snd =
                eqToHom ((hsndEq b x0).symm.trans
                  (congrArg ((schemeStackMap g).app ⟨b⟩).toFunctor.obj
                    hsndobj)) from hdisc _ _]
              exact eqToHom_map _ _
            apply (cancel_epi
              (eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj (hfstEq b x0)).symm)).mp
            trans (a.app ⟨b⟩).toFunctor.map eIso2.hom.fst ≫ za.iso.hom
            · rw [stepF2]
              exact (Category.assoc _ _ _).symm.trans
                (congrArg (· ≫ za.iso.hom) (eqToHom_trans _ _))
            · trans (Rrep.objOf (ε.hom.app b (x0.down.as ≫ jR))).iso.hom ≫
                  (a.app ⟨b⟩).toFunctor.map eIso2.hom.snd
              · exact eIso2.hom.w
              · trans (Rrep.objOf (ε.hom.app b (x0.down.as ≫ jR))).iso.hom ≫
                    eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj
                      ((hsndEq b x0).symm.trans
                        (congrArg ((schemeStackMap g).app ⟨b⟩).toFunctor.obj
                          hsndobj)))
                · exact congrArg _ stepR2
                · trans (Rrep.objOf (ε.hom.app b (x0.down.as ≫ jR))).iso.hom ≫
                      (eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj
                          (hsndEq b x0)).symm ≫
                        eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj
                          (congrArg ((schemeStackMap g).app ⟨b⟩).toFunctor.obj
                            hsndobj)))
                  · exact congrArg _ (eqToHom_trans _ _).symm
                  · have hAA : ∀ {Z : X.toSchPseudofunctor.obj ⟨b⟩}
                        (w : (a.app ⟨b⟩).toFunctor.obj
                          (Rrep.objOf (ε.hom.app b (x0.down.as ≫ jR))).fst ⟶ Z),
                        eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj
                            (hfstEq b x0)).symm ≫
                          eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj
                            (hfstEq b x0)) ≫ w = w :=
                      fun w => (eqToIso (congrArg (a.app ⟨b⟩).toFunctor.obj
                        (hfstEq b x0))).inv_hom_id_assoc w
                    exact (((congrArg
                      (fun t => eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj
                        (hfstEq b x0)).symm ≫ t)
                      (Category.assoc
                        (eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj (hfstEq b x0)))
                        ((Rrep.objOf (ε.hom.app b (x0.down.as ≫ jR))).iso.hom ≫
                          eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj
                            (hsndEq b x0)).symm)
                        (eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj
                          (congrArg ((schemeStackMap g).app ⟨b⟩).toFunctor.obj
                            hsndobj))))).trans
                      (hAA (((Rrep.objOf (ε.hom.app b (x0.down.as ≫ jR))).iso.hom ≫
                        eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj
                          (hsndEq b x0)).symm) ≫
                        eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj
                          (congrArg ((schemeStackMap g).app ⟨b⟩).toFunctor.obj
                            hsndobj))))).trans
                    (Category.assoc
                      ((Rrep.objOf (ε.hom.app b (x0.down.as ≫ jR))).iso.hom)
                      (eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj
                        (hsndEq b x0)).symm)
                      (eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj
                        (congrArg ((schemeStackMap g).app ⟨b⟩).toFunctor.obj
                          hsndobj))))).symm
          exact ⟨x0, ⟨CategoricalPullback.mkIso (eqToIso hfstobj)
            (eqToIso hsndobj) hw'⟩⟩ }
      naturality := by
        intro b b' u
        refine NatIso.ofComponents (fun x => ?_) (fun {x y} f => by
          apply CategoricalPullback.hom_ext <;> apply hdisc)
        have fstEq : ((((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
              (yoneda.obj R')).map u.toLoc).toFunctor ⋙ objFun b').obj x).fst =
            ((objFun b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} cleg cleg u).obj x).fst :=
          rfl
        have sndEq : ((((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
              (yoneda.obj R')).map u.toLoc).toFunctor ⋙ objFun b').obj x).snd =
            ((objFun b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} cleg cleg u).obj x).snd :=
          rfl
        refine CategoricalPullback.mkIso (eqToIso fstEq) (eqToIso sndEq) ?_
        have hεnat : ε.hom.app b'
            ((((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
              (yoneda.obj R')).map u.toLoc).toFunctor.obj x).down.as ≫ jR) =
            Rrep.space.map u (ε.hom.app b (x.down.as ≫ jR)) := by
          have htmp := congrArg
            (fun τ : (yoneda.obj R).obj b ⟶ Rrep.space.obj b' => τ (x.down.as ≫ jR))
            (ε.hom.naturality u)
          simpa using htmp
        have hconv1 : eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj
              (congrArg ((schemeStackMap g).app ⟨b'⟩).toFunctor.obj fstEq)) =
            (a.app ⟨b'⟩).toFunctor.map
              (((schemeStackMap g).app ⟨b'⟩).toFunctor.map (eqToHom fstEq)) :=
          (eqToHom_map (a.app ⟨b'⟩).toFunctor _).symm.trans
            (congrArg (a.app ⟨b'⟩).toFunctor.map
              (eqToHom_map ((schemeStackMap g).app ⟨b'⟩).toFunctor fstEq).symm)
        exact (naturality_w_aux1 hεs hεt hjS hjT u x fstEq sndEq hfstEq hsndEq hεnat).trans
          (hconv1 ▸ ((naturality_w_aux2 hεs hεt hjS hjT u x fstEq sndEq hfstEq hsndEq).trans
            (naturality_w_aux3 hεs hεt hjS hjT u x fstEq sndEq hfstEq hsndEq hεnat))) }
  have hobjOf_pointOf : ∀ {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (cleg.app ⟨b⟩).toFunctor (cleg.app ⟨b⟩).toFunctor),
      Rrep'.objOf (Rrep'.pointOf c) ≅ c := by
    intro b c
    letI := Rrep'.isEquivalence b
    exact (Rrep'.equiv b).asEquivalence.counitIso.app c
  have hmcS : ∀ {T : Scheme.{u}}
      (c : CategoricalPullback (cleg.app ⟨op T⟩).toFunctor
        (cleg.app ⟨op T⟩).toFunctor),
      (Rrep'.pointOf c) ≫ s' = pt (yoneda.obj U') c.fst :=
    fun c => hom_eq (yoneda.obj U') (hobjOf_pointOf c).hom.fst
  have hmcT : ∀ {T : Scheme.{u}}
      (c : CategoricalPullback (cleg.app ⟨op T⟩).toFunctor
        (cleg.app ⟨op T⟩).toFunctor),
      (Rrep'.pointOf c) ≫ t' = pt (yoneda.obj U') c.snd :=
    fun c => hom_eq (yoneda.obj U') (hobjOf_pointOf c).hom.snd
  have hpointOf_jR : ∀ {T : Scheme.{u}}
      (c : CategoricalPullback (cleg.app ⟨op T⟩).toFunctor
        (cleg.app ⟨op T⟩).toFunctor),
      ε.hom.app (op T) ((Rrep'.pointOf c) ≫ jR) =
        Rrep.pointOf ⟨⟨⟨pt (yoneda.obj U') c.fst ≫ g⟩⟩,
          ⟨⟨pt (yoneda.obj U') c.snd ≫ g⟩⟩, c.iso⟩ := by
    intro T c
    have hpt1 : ε.hom.app (op T) ((Rrep'.pointOf c) ≫ jR) =
        Rrep.pointOf (Rrep.objOf (ε.hom.app (op T) ((Rrep'.pointOf c) ≫ jR))) :=
      (Rrep.pointOf_objOf _).symm
    rw [hpt1]
    apply (Rrep.pointOf_eq_iff).mpr
    have hfstproof : (Rrep.objOf (ε.hom.app (op T) ((Rrep'.pointOf c) ≫ jR))).fst =
        (⟨⟨pt (yoneda.obj U') c.fst ≫ g⟩⟩ :
          (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩) := by
      apply pt_injective (P := yoneda.obj U)
      show pt (yoneda.obj U)
          (Rrep.objOf (ε.hom.app (op T) ((Rrep'.pointOf c) ≫ jR))).fst =
        pt (yoneda.obj U') c.fst ≫ g
      calc pt (yoneda.obj U)
            (Rrep.objOf (ε.hom.app (op T) ((Rrep'.pointOf c) ≫ jR))).fst
          = (Rrep'.pointOf c) ≫ jR ≫ s :=
            (SpaceRep.toSource_app Rrep (op T) _).symm.trans (by
              have htmp := congrArg
                (fun τ => τ.app (op T) ((Rrep'.pointOf c) ≫ jR)) hεs
              simpa using htmp)
        _ = (Rrep'.pointOf c) ≫ s' ≫ g := by
            rw [hjS]
        _ = pt (yoneda.obj U') c.fst ≫ g := by
            rw [← Category.assoc, hmcS c]
    have hsndproof : (Rrep.objOf (ε.hom.app (op T) ((Rrep'.pointOf c) ≫ jR))).snd =
        (⟨⟨pt (yoneda.obj U') c.snd ≫ g⟩⟩ :
          (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩) := by
      apply pt_injective (P := yoneda.obj U)
      show pt (yoneda.obj U)
          (Rrep.objOf (ε.hom.app (op T) ((Rrep'.pointOf c) ≫ jR))).snd =
        pt (yoneda.obj U') c.snd ≫ g
      calc pt (yoneda.obj U)
            (Rrep.objOf (ε.hom.app (op T) ((Rrep'.pointOf c) ≫ jR))).snd
          = (Rrep'.pointOf c) ≫ jR ≫ t :=
            (SpaceRep.toBase_app Rrep (op T) _).symm.trans (by
              have htmp := congrArg
                (fun τ => τ.app (op T) ((Rrep'.pointOf c) ≫ jR)) hεt
              simpa using htmp)
        _ = (Rrep'.pointOf c) ≫ t' ≫ g := by
            rw [hjT]
        _ = pt (yoneda.obj U') c.snd ≫ g := by
            rw [← Category.assoc, hmcT c]
    have hαeq : ((objFun (op T)).obj ⟨⟨Rrep'.pointOf c⟩⟩).fst = c.fst := by
      apply pt_injective (P := yoneda.obj U')
      exact hmcS c
    have hβeq : ((objFun (op T)).obj ⟨⟨Rrep'.pointOf c⟩⟩).snd = c.snd := by
      apply pt_injective (P := yoneda.obj U')
      exact hmcT c
    have stepφ1 : (cleg.app ⟨op T⟩).toFunctor.map (hobjOf_pointOf c).hom.fst =
        eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
          (hfstEq (op T) ⟨⟨Rrep'.pointOf c⟩⟩)) ≫
          eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj hfstproof) := by
      have h1 : ((schemeStackMap g).app ⟨op T⟩).toFunctor.map
            (hobjOf_pointOf c).hom.fst =
          eqToHom (congrArg ((schemeStackMap g).app ⟨op T⟩).toFunctor.obj
            hαeq) := hdisc _ _
      have h2 : (a.app ⟨op T⟩).toFunctor.map
            (eqToHom (congrArg ((schemeStackMap g).app ⟨op T⟩).toFunctor.obj
              hαeq)) =
          eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
            (congrArg ((schemeStackMap g).app ⟨op T⟩).toFunctor.obj hαeq)) :=
        eqToHom_map _ _
      exact (congrArg (a.app ⟨op T⟩).toFunctor.map h1).trans
        (h2.trans (eqToHom_trans _ _).symm)
    have stepφ2 : (cleg.app ⟨op T⟩).toFunctor.map (hobjOf_pointOf c).hom.snd =
        eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
          (hsndEq (op T) ⟨⟨Rrep'.pointOf c⟩⟩)) ≫
          eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj hsndproof) := by
      have h1 : ((schemeStackMap g).app ⟨op T⟩).toFunctor.map
            (hobjOf_pointOf c).hom.snd =
          eqToHom (congrArg ((schemeStackMap g).app ⟨op T⟩).toFunctor.obj
            hβeq) := hdisc _ _
      have h2 : (a.app ⟨op T⟩).toFunctor.map
            (eqToHom (congrArg ((schemeStackMap g).app ⟨op T⟩).toFunctor.obj
              hβeq)) =
          eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
            (congrArg ((schemeStackMap g).app ⟨op T⟩).toFunctor.obj hβeq)) :=
        eqToHom_map _ _
      exact (congrArg (a.app ⟨op T⟩).toFunctor.map h1).trans
        (h2.trans (eqToHom_trans _ _).symm)
    refine ⟨CategoricalPullback.mkIso (eqToIso hfstproof) (eqToIso hsndproof) ?_⟩
    have step1 : (a.app ⟨op T⟩).toFunctor.map (eqToIso hfstproof).hom =
        eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj hfstproof) :=
      eqToHom_map (a.app ⟨op T⟩).toFunctor hfstproof
    have step2 : (a.app ⟨op T⟩).toFunctor.map (eqToIso hsndproof).hom =
        eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj hsndproof) :=
      eqToHom_map (a.app ⟨op T⟩).toFunctor hsndproof
    rw [step1, step2]
    apply (cancel_epi
      (eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
        (hfstEq (op T) ⟨⟨Rrep'.pointOf c⟩⟩)))).mp
    trans (cleg.app ⟨op T⟩).toFunctor.map (hobjOf_pointOf c).hom.fst ≫ c.iso.hom
    · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) stepφ1.symm)
    · trans ((objFun (op T)).obj ⟨⟨Rrep'.pointOf c⟩⟩).iso.hom ≫
          (cleg.app ⟨op T⟩).toFunctor.map (hobjOf_pointOf c).hom.snd
      · exact (hobjOf_pointOf c).hom.w
      · erw [hobjFun_iso_hom]
        erw [stepφ2]
        have hAA : ∀ {Z : X.toSchPseudofunctor.obj ⟨op T⟩}
            (w : (a.app ⟨op T⟩).toFunctor.obj
              (Rrep.objOf (ε.hom.app (op T) (Rrep'.pointOf c ≫ jR))).snd ⟶ Z),
            eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
                (hsndEq (op T) ⟨⟨Rrep'.pointOf c⟩⟩)).symm ≫
              eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
                (hsndEq (op T) ⟨⟨Rrep'.pointOf c⟩⟩)) ≫ w = w :=
          fun w => (eqToIso (congrArg (a.app ⟨op T⟩).toFunctor.obj
            (hsndEq (op T) ⟨⟨Rrep'.pointOf c⟩⟩))).inv_hom_id_assoc w
        erw [Category.assoc
          (eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
            (hfstEq (op T) ⟨⟨Rrep'.pointOf c⟩⟩)))
          ((Rrep.objOf (ε.hom.app (op T) (Rrep'.pointOf c ≫ jR))).iso.hom ≫
            eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
              (hsndEq (op T) ⟨⟨Rrep'.pointOf c⟩⟩)).symm)
          (eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
              (hsndEq (op T) ⟨⟨Rrep'.pointOf c⟩⟩)) ≫
            eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj hsndproof))]
        erw [Category.assoc
          ((Rrep.objOf (ε.hom.app (op T) (Rrep'.pointOf c ≫ jR))).iso.hom)
          (eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
            (hsndEq (op T) ⟨⟨Rrep'.pointOf c⟩⟩)).symm)
          (eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
              (hsndEq (op T) ⟨⟨Rrep'.pointOf c⟩⟩)) ≫
            eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj hsndproof))]
        erw [hAA]
  refine ⟨Rrep', R', Iso.refl _, s', t', jR, hjS, hjT, GR', rfl, rfl, ?_, ?_, ?_,
    hs'flat, ht'flat, hs'lfp, ht'lfp, hunit'_jR,
    hinv'_jR, ?_, ?_⟩
  · ext b x
    simp only [Iso.refl_hom, NatTrans.comp_app, NatTrans.id_app, Category.id_comp]
    show Rrep'.toSource.app b x = (yoneda.map s').app b x
    rw [SpaceRep.toSource_app]
    rfl
  · ext b x
    simp only [Iso.refl_hom, NatTrans.comp_app, NatTrans.id_app, Category.id_comp]
    show Rrep'.toBase.app b x = (yoneda.map t').app b x
    rw [SpaceRep.toBase_app]
    rfl
  · refine { unit_match := ?_, inverse_match := ?_, composition_match := ?_ }
    · intro T m
      simp only [Iso.refl_hom, NatTrans.id_app]
      show m ≫ unit' = Rrep'.pointOf ⟨⟨⟨m⟩⟩, ⟨⟨m⟩⟩, Iso.refl _⟩
      apply hR'ext
      · simp only [Category.assoc, hunit'_s', Category.comp_id]
        exact (hmcS ⟨⟨⟨m⟩⟩, ⟨⟨m⟩⟩, Iso.refl _⟩).symm
      · simp only [Category.assoc, hunit'_t', Category.comp_id]
        exact (hmcT ⟨⟨⟨m⟩⟩, ⟨⟨m⟩⟩, Iso.refl _⟩).symm
      · simp only [Category.assoc, hunit'_jR]
        have key : ε.hom.app (op T) (m ≫ g ≫ G.unit) =
            ε.hom.app (op T)
              ((Rrep'.pointOf ⟨⟨⟨m⟩⟩, ⟨⟨m⟩⟩, Iso.refl _⟩) ≫ jR) := by
          rw [hpointOf_jR]
          exact hmatchG.unit_match (m ≫ g)
        have htmp := congrArg (ε.inv.app (op T)) key
        simpa using htmp
    · intro T m₀
      simp only [Iso.refl_hom, NatTrans.id_app]
      show m₀ ≫ inverse' = Rrep'.pointOf
        ⟨(Rrep'.objOf m₀).snd, (Rrep'.objOf m₀).fst, (Rrep'.objOf m₀).iso.symm⟩
      apply hR'ext
      · simp only [Category.assoc, hinv'_s']
        exact (hmcS ⟨(Rrep'.objOf m₀).snd, (Rrep'.objOf m₀).fst,
          (Rrep'.objOf m₀).iso.symm⟩).symm
      · simp only [Category.assoc, hinv'_t']
        exact (hmcT ⟨(Rrep'.objOf m₀).snd, (Rrep'.objOf m₀).fst,
          (Rrep'.objOf m₀).iso.symm⟩).symm
      · simp only [Category.assoc, hinv'_jR]
        have key : ε.hom.app (op T) ((m₀ ≫ jR) ≫ G.inverse) =
            ε.hom.app (op T)
              ((Rrep'.pointOf ⟨(Rrep'.objOf m₀).snd, (Rrep'.objOf m₀).fst,
                (Rrep'.objOf m₀).iso.symm⟩) ≫ jR) := by
          rw [hpointOf_jR, hmatchG.inverse_match]
          apply (Rrep.pointOf_eq_iff).mpr
          refine ⟨CategoricalPullback.mkIso (eqToIso (hsndEq (op T) ⟨⟨m₀⟩⟩).symm)
            (eqToIso (hfstEq (op T) ⟨⟨m₀⟩⟩).symm) ?_⟩
          have step1 : (a.app ⟨op T⟩).toFunctor.map
                (eqToIso (hsndEq (op T) ⟨⟨m₀⟩⟩).symm).hom =
              eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
                (hsndEq (op T) ⟨⟨m₀⟩⟩).symm) :=
            eqToHom_map (a.app ⟨op T⟩).toFunctor (hsndEq (op T) ⟨⟨m₀⟩⟩).symm
          have step2 : (a.app ⟨op T⟩).toFunctor.map
                (eqToIso (hfstEq (op T) ⟨⟨m₀⟩⟩).symm).hom =
              eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
                (hfstEq (op T) ⟨⟨m₀⟩⟩).symm) :=
            eqToHom_map (a.app ⟨op T⟩).toFunctor (hfstEq (op T) ⟨⟨m₀⟩⟩).symm
          have hinv : ((objFun (op T)).obj ⟨⟨m₀⟩⟩).iso.inv =
              eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
                  (hsndEq (op T) ⟨⟨m₀⟩⟩)) ≫
                (Rrep.objOf (ε.hom.app (op T) (m₀ ≫ jR))).iso.inv ≫
                  eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
                    (hfstEq (op T) ⟨⟨m₀⟩⟩)).symm := by
            have hAA1' : eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
                  (hfstEq (op T) ⟨⟨m₀⟩⟩)) ≫
                eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
                  (hfstEq (op T) ⟨⟨m₀⟩⟩)).symm = 𝟙 _ :=
              (eqToIso (congrArg (a.app ⟨op T⟩).toFunctor.obj
                (hfstEq (op T) ⟨⟨m₀⟩⟩))).hom_inv_id
            have hAA2' : ∀ {Z : X.toSchPseudofunctor.obj ⟨op T⟩}
                (w : (a.app ⟨op T⟩).toFunctor.obj
                  (Rrep.objOf (ε.hom.app (op T) (m₀ ≫ jR))).snd ⟶ Z),
                eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
                    (hsndEq (op T) ⟨⟨m₀⟩⟩)).symm ≫
                  eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
                    (hsndEq (op T) ⟨⟨m₀⟩⟩)) ≫ w = w :=
              fun w => (eqToIso (congrArg (a.app ⟨op T⟩).toFunctor.obj
                (hsndEq (op T) ⟨⟨m₀⟩⟩))).inv_hom_id_assoc w
            apply (cancel_epi ((objFun (op T)).obj ⟨⟨m₀⟩⟩).iso.hom).mp
            rw [Iso.hom_inv_id]
            erw [hobjFun_iso_hom]
            erw [Category.assoc
              (eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
                (hfstEq (op T) ⟨⟨m₀⟩⟩)))
              ((Rrep.objOf (ε.hom.app (op T) (m₀ ≫ jR))).iso.hom ≫
                eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
                  (hsndEq (op T) ⟨⟨m₀⟩⟩)).symm)
              (eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
                  (hsndEq (op T) ⟨⟨m₀⟩⟩)) ≫
                (Rrep.objOf (ε.hom.app (op T) (m₀ ≫ jR))).iso.inv ≫
                eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
                  (hfstEq (op T) ⟨⟨m₀⟩⟩)).symm)]
            erw [Category.assoc
              ((Rrep.objOf (ε.hom.app (op T) (m₀ ≫ jR))).iso.hom)
              (eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
                (hsndEq (op T) ⟨⟨m₀⟩⟩)).symm)
              (eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
                  (hsndEq (op T) ⟨⟨m₀⟩⟩)) ≫
                (Rrep.objOf (ε.hom.app (op T) (m₀ ≫ jR))).iso.inv ≫
                eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
                  (hfstEq (op T) ⟨⟨m₀⟩⟩)).symm)]
            erw [hAA2']
            simp only [Iso.hom_inv_id_assoc, Category.comp_id, hAA1']
            try rfl
          erw [step1, step2]
          simp only [Iso.symm_hom, hinv, Category.assoc]
          have hAA2' : eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
                (hsndEq (op T) ⟨⟨m₀⟩⟩)).symm ≫
              eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
                (hsndEq (op T) ⟨⟨m₀⟩⟩)) = 𝟙 _ :=
            (eqToIso (congrArg (a.app ⟨op T⟩).toFunctor.obj
              (hsndEq (op T) ⟨⟨m₀⟩⟩))).inv_hom_id
          erw [show (Rrep'.objOf m₀).iso.inv = ((objFun (op T)).obj ⟨⟨m₀⟩⟩).iso.inv from rfl, hinv]
          erw [← Category.assoc
            (eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj (hsndEq (op T) ⟨⟨m₀⟩⟩).symm))
            (eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj (hsndEq (op T) ⟨⟨m₀⟩⟩)))
            (((Rrep.objOf (ε.hom.app (op T) (m₀ ≫ jR))).iso.inv ≫
              (eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj (hfstEq (op T) ⟨⟨m₀⟩⟩)).symm)))]
          erw [hAA2', Category.id_comp] <;> rfl
        have htmp := congrArg (ε.inv.app (op T)) key
        simpa using htmp
    · intro T p q h hmid
      simp only [Iso.refl_hom, NatTrans.id_app]
      have h' : p ≫ t' = q ≫ s' := h
      have hmid' : (Rrep'.objOf p).snd = (Rrep'.objOf q).fst := hmid
      show pullback.lift p q h ≫ comp' = Rrep'.pointOf
        ⟨(Rrep'.objOf p).fst, (Rrep'.objOf q).snd,
          (Rrep'.objOf p).iso ≪≫
            eqToIso (congrArg (cleg.app ⟨op T⟩).toFunctor.obj hmid') ≪≫
              (Rrep'.objOf q).iso⟩
      apply hR'ext
      · rw [show pullback.lift p q h = pullback.lift p q h' from rfl]
        simp only [Category.assoc, hcomp'_s', pullback.lift_fst_assoc]
        exact (hmcS ⟨(Rrep'.objOf p).fst, (Rrep'.objOf q).snd,
          (Rrep'.objOf p).iso ≪≫
            eqToIso (congrArg (cleg.app ⟨op T⟩).toFunctor.obj hmid') ≪≫
              (Rrep'.objOf q).iso⟩).symm
      · rw [show pullback.lift p q h = pullback.lift p q h' from rfl]
        simp only [Category.assoc, hcomp'_t', pullback.lift_snd_assoc]
        exact (hmcT ⟨(Rrep'.objOf p).fst, (Rrep'.objOf q).snd,
          (Rrep'.objOf p).iso ≪≫
            eqToIso (congrArg (cleg.app ⟨op T⟩).toFunctor.obj hmid') ≪≫
              (Rrep'.objOf q).iso⟩).symm
      · rw [Category.assoc, hcomp'_jR_apply,
          show pullback.lift p q h = pullback.lift p q h' from rfl]
        simp only [pullback.lift_fst_assoc, pullback.lift_snd_assoc]
        have hl : (p ≫ jR) ≫ G.target = (q ≫ jR) ≫ G.source := by
          simpa only [Category.assoc, pullback.lift_fst_assoc,
            pullback.lift_snd_assoc] using hl_of (pullback.lift p q h)
        have hmidR : (Rrep.objOf (ε.hom.app (op T) (p ≫ jR))).snd =
            (Rrep.objOf (ε.hom.app (op T) (q ≫ jR))).fst := by
          apply pt_injective (P := yoneda.obj U)
          calc pt (yoneda.obj U)
                (Rrep.objOf (ε.hom.app (op T) (p ≫ jR))).snd
              = (p ≫ jR) ≫ t :=
                (SpaceRep.toBase_app Rrep (op T) _).symm.trans (by
                  have htmp := congrArg (fun τ => τ.app (op T) (p ≫ jR)) hεt
                  simpa using htmp)
            _ = p ≫ t' ≫ g :=
                (Category.assoc _ _ _).trans (congrArg (p ≫ ·) hjT)
            _ = q ≫ s' ≫ g :=
                (Category.assoc _ _ _).symm.trans
                  ((congrArg (· ≫ g) h).trans (Category.assoc _ _ _))
            _ = (q ≫ jR) ≫ s :=
                (congrArg (q ≫ ·) hjS.symm).trans (Category.assoc _ _ _).symm
            _ = pt (yoneda.obj U)
                  (Rrep.objOf (ε.hom.app (op T) (q ≫ jR))).fst := by
                have keyS2 : Rrep.toSource.app (op T)
                    (ε.hom.app (op T) (q ≫ jR)) = (q ≫ jR) ≫ s := by
                  have htmp := congrArg (fun τ => τ.app (op T) (q ≫ jR)) hεs
                  simpa using htmp
                exact keyS2.symm.trans (SpaceRep.toSource_app Rrep (op T) _)
        have key : ε.hom.app (op T)
              (pullback.lift (p ≫ jR) (q ≫ jR) hl ≫ G.composition) =
            ε.hom.app (op T)
              ((Rrep'.pointOf ⟨(Rrep'.objOf p).fst, (Rrep'.objOf q).snd,
                (Rrep'.objOf p).iso ≪≫
                  eqToIso (congrArg (cleg.app ⟨op T⟩).toFunctor.obj hmid') ≪≫
                    (Rrep'.objOf q).iso⟩) ≫ jR) := by
          rw [hpointOf_jR, hmatchG.composition_match _ _ hl hmidR]
          apply (Rrep.pointOf_eq_iff).mpr
          refine ⟨CategoricalPullback.mkIso
            (eqToIso (hfstEq (op T) ⟨⟨p⟩⟩).symm)
            (eqToIso (hsndEq (op T) ⟨⟨q⟩⟩).symm) ?_⟩
          have step1 : (a.app ⟨op T⟩).toFunctor.map
                (eqToIso (hfstEq (op T) ⟨⟨p⟩⟩).symm).hom =
              eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
                (hfstEq (op T) ⟨⟨p⟩⟩).symm) := eqToHom_map (a.app ⟨op T⟩).toFunctor (hfstEq (op T) ⟨⟨p⟩⟩).symm
          have step2 : (a.app ⟨op T⟩).toFunctor.map
                (eqToIso (hsndEq (op T) ⟨⟨q⟩⟩).symm).hom =
              eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj
                (hsndEq (op T) ⟨⟨q⟩⟩).symm) := eqToHom_map (a.app ⟨op T⟩).toFunctor (hsndEq (op T) ⟨⟨q⟩⟩).symm
          have hPiso : (Rrep'.objOf p).iso.hom =
              ((objFun (op T)).obj ⟨⟨p⟩⟩).iso.hom := rfl
          have hQiso : (Rrep'.objOf q).iso.hom =
              ((objFun (op T)).obj ⟨⟨q⟩⟩).iso.hom := rfl
          erw [step1, step2]
          simp only [Iso.trans_hom, Category.assoc, eqToHom_trans,
            eqToHom_refl, Category.id_comp, Category.comp_id]
          erw [hPiso, hQiso, hobjFun_iso_hom, hobjFun_iso_hom]
          simp only [Category.assoc, eqToHom_trans,
            eqToHom_refl, Category.id_comp, Category.comp_id]
          have hchain : ∀ {C : Type (u + 1)} [Category C]
              {P1 P2 Q1 Q2 A M1 M2 N : C} {f : P1 ⟶ P2} {g : Q1 ⟶ Q2}
              {a1 : P1 = A} {a2 : A = P1} {a3 : P2 = M1} {a4 : M1 = M2} {a5 : M2 = Q1}
              {a6 : Q2 = N} {a7 : P2 = Q1} {a8 : Q2 = N},
              eqToHom a1 ≫ (eqToHom a2 ≫ f ≫ eqToHom a3) ≫ (eqToIso a4).hom ≫
                eqToHom a5 ≫ g ≫ eqToHom a6 =
              (f ≫ (eqToIso a7).hom ≫ g) ≫ eqToHom a8 := by
            intro C _ P1 P2 Q1 Q2 A M1 M2 N f g a1 a2 a3 a4 a5 a6 a7 a8
            rw [show (eqToIso a4).hom = eqToHom a4 from rfl,
                show (eqToIso a7).hom = eqToHom a7 from rfl,
                ← Category.assoc (eqToHom a1) (eqToHom a2 ≫ f ≫ eqToHom a3)
                  (eqToHom a4 ≫ eqToHom a5 ≫ g ≫ eqToHom a6),
                ← Category.assoc (eqToHom a1) (eqToHom a2) (f ≫ eqToHom a3),
                eqToHom_trans,
                show eqToHom (a1.trans a2) = 𝟙 P1 from eqToHom_refl P1 (a1.trans a2),
                Category.id_comp,
                Category.assoc f (eqToHom a3)
                  (eqToHom a4 ≫ eqToHom a5 ≫ g ≫ eqToHom a6),
                ← Category.assoc (eqToHom a3) (eqToHom a4)
                  (eqToHom a5 ≫ g ≫ eqToHom a6),
                ← Category.assoc (eqToHom a3 ≫ eqToHom a4) (eqToHom a5)
                  (g ≫ eqToHom a6),
                eqToHom_trans, eqToHom_trans,
                show eqToHom ((a3.trans a4).trans a5) = eqToHom a7 from rfl,
                ← Category.assoc f (eqToHom a7) (g ≫ eqToHom a6),
                ← Category.assoc (f ≫ eqToHom a7) g (eqToHom a6),
                ← Category.assoc f (eqToHom a7) g,
                show eqToHom a6 = eqToHom a8 from rfl]
          exact hchain
        have htmp := congrArg (ε.inv.app (op T)) key
        simpa using htmp
  · intro T p q h
    have h' : p ≫ t' = q ≫ s' := h
    have hcompGR : GR'.composition = comp' := rfl
    rw [hcompGR, hcomp'_jR_apply,
      show pullback.lift p q h = pullback.lift p q h' from rfl]
    congr 1
    apply pullback.hom_ext <;>
      simp only [pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
        pullback.lift_snd_assoc]
  · intro T a₁ b c hab hbc
    exact hR'pull a₁ b c hab hbc

end HodgeAtoms.Stack
