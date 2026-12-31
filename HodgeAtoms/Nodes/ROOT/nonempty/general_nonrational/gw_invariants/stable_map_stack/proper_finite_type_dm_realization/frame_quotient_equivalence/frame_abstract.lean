module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_transport

public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory MonObj

namespace HodgeAtoms.Stack

/-- Reading a frame of the torsor, pulled back to the base of the torsor module, through the base
change isomorphism gives the transport of the pulled-back tautological frame. -/
private theorem frameRead_comp {S0 : Scheme.{u}} {S E T : Over S0}
    (F : LocallyDiscrete (Over S0)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) (I : Type u)
    (V : ∀ T : Over S0, F.obj ⟨op T⟩ → T.left.Modules)
    (t : ∀ (T : Over S0) (X X' : F.obj ⟨op T⟩), (X ⟶ X') → (V T X ≅ V T X'))
    (β : ∀ (T' T : Over S0) (a : T' ⟶ T) (X : F.obj ⟨op T⟩),
      (Scheme.Modules.pullback a.left).obj (V T X) ≅ V T' ((F.map a.op.toLoc).toFunctor.obj X))
    (hC : ∀ (R S T : Over S0) (a : S ⟶ T) (b : R ⟶ S) (X : F.obj ⟨op T⟩),
      (Scheme.Modules.pullback b.left).map (β S T a X).hom ≫
          (β R S b ((F.map a.op.toLoc).toFunctor.obj X)).hom ≫
          (t R _ _ ((F.mapComp a.op.toLoc b.op.toLoc).inv.toNatTrans.app X)).hom =
        (Scheme.Modules.pullbackComp b.left a.left).hom.app (V T X) ≫ (β R T (b ≫ a) X).hom)
    (π : E ⟶ S) (ξ : F.obj ⟨op S⟩)
    (τ : SheafOfModules.free (R := E.left.ringCatSheaf) I ≅
      V E ((F.map π.op.toLoc).toFunctor.obj ξ))
    (s : T ⟶ S) (l : T ⟶ E) (h : l ≫ π = s) :
    ((SheafOfModules.pullbackObjFreeIso l.left.toRingCatSheafHom I).symm ≪≫
        (Scheme.Modules.pullback l.left).mapIso (τ ≪≫ (β E S π ξ).symm) ≪≫
        (Scheme.Modules.pullbackComp l.left π.left).app (V S ξ) ≪≫
        (Scheme.Modules.pullbackCongr
          (congrArg (fun k : T ⟶ S => k.left) h)).app (V S ξ)).hom ≫ (β T S s ξ).hom =
      (((SheafOfModules.pullbackObjFreeIso l.left.toRingCatSheafHom I).symm ≪≫
          (Scheme.Modules.pullback l.left).mapIso τ ≪≫ β T E l _) ≪≫
        t T _ _ ((F.mapComp' π.op.toLoc l.op.toLoc s.op.toLoc
          (by subst h; rfl)).inv.toNatTrans.app ξ)).hom := by
  subst h
  have hm : F.mapComp' π.op.toLoc l.op.toLoc (l ≫ π).op.toLoc rfl =
      F.mapComp π.op.toLoc l.op.toLoc :=
    Pseudofunctor.mapComp'_eq_mapComp _ _ _
  rw [hm]
  have hcg : (Scheme.Modules.pullbackCongr
      (show l.left ≫ π.left = (l ≫ π).left from rfl)).hom.app (V S ξ) = 𝟙 _ := rfl
  have hfr : ((SheafOfModules.pullbackObjFreeIso l.left.toRingCatSheafHom I).symm ≪≫
        (Scheme.Modules.pullback l.left).mapIso (τ ≪≫ (β E S π ξ).symm) ≪≫
        (Scheme.Modules.pullbackComp l.left π.left).app (V S ξ) ≪≫
        (Scheme.Modules.pullbackCongr
          (show l.left ≫ π.left = (l ≫ π).left from rfl)).app (V S ξ)).hom =
      (SheafOfModules.pullbackObjFreeIso l.left.toRingCatSheafHom I).inv ≫
        (Scheme.Modules.pullback l.left).map (τ.hom ≫ (β E S π ξ).inv) ≫
          (Scheme.Modules.pullbackComp l.left π.left).hom.app (V S ξ) := by
    refine congrArg (fun k => (SheafOfModules.pullbackObjFreeIso
      l.left.toRingCatSheafHom I).inv ≫
        (Scheme.Modules.pullback l.left).map (τ.hom ≫ (β E S π ξ).inv) ≫ k) ?_
    exact (congrArg (fun m => (Scheme.Modules.pullbackComp l.left π.left).hom.app
      (V S ξ) ≫ m) hcg).trans (Category.comp_id _)
  refine (congrArg (fun k => k ≫ (β T S (l ≫ π) ξ).hom) hfr).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun k => (SheafOfModules.pullbackObjFreeIso
    l.left.toRingCatSheafHom I).inv ≫ k) (Category.assoc _ _ _)).trans ?_
  exact frameAt_comp π.left l.left I (V S ξ) _ _ _ (β E S π ξ)
    (β T E l _).hom _ (β T S (l ≫ π) ξ).hom τ (hC T E S π l ξ)

/-- Let `V` assign to the objects of a stack in groupoids `F` modules on their bases, compatibly
with arrows and base change, and let `u` over a `G`-scheme `P` be a universal framed object.
Then `F` is equivalent to `[P/G]`, and the torsor of an object is the torsor of frames of its
module. -/
@[blueprint "HodgeAtoms.Stack.frameModulePresentation_exists"]
theorem frameModulePresentation_exists {S0 : Scheme.{u}} {G P : Over S0} [GrpObj G] [ModObj G P]
    [Smooth G.hom]
    (F : LocallyDiscrete (Over S0)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hG : ∀ U : (Over S0)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    [F.IsStack (Scheme.fppfTopology.over S0)]
    (I : Type u)
    (V : ∀ T : Over S0, F.obj ⟨op T⟩ → T.left.Modules)
    (t : ∀ (T : Over S0) (X X' : F.obj ⟨op T⟩), (X ⟶ X') → (V T X ≅ V T X'))
    (t_id : ∀ T X, t T X X (𝟙 X) = Iso.refl _)
    (t_comp : ∀ T X X' X'' (f : X ⟶ X') (g : X' ⟶ X''),
      t T X X'' (f ≫ g) = t T X X' f ≪≫ t T X' X'' g)
    (β : ∀ (T' T : Over S0) (a : T' ⟶ T) (X : F.obj ⟨op T⟩),
      (Scheme.Modules.pullback a.left).obj (V T X) ≅ V T' ((F.map a.op.toLoc).toFunctor.obj X))
    (hN : ∀ (T' T : Over S0) (a : T' ⟶ T) (X X' : F.obj ⟨op T⟩) (f : X ⟶ X'),
      (Scheme.Modules.pullback a.left).map (t T X X' f).hom ≫ (β T' T a X').hom =
        (β T' T a X).hom ≫ (t T' _ _ ((F.map a.op.toLoc).toFunctor.map f)).hom)
    (hC : ∀ (R S T : Over S0) (a : S ⟶ T) (b : R ⟶ S) (X : F.obj ⟨op T⟩),
      (Scheme.Modules.pullback b.left).map (β S T a X).hom ≫
          (β R S b ((F.map a.op.toLoc).toFunctor.obj X)).hom ≫
          (t R _ _ ((F.mapComp a.op.toLoc b.op.toLoc).inv.toNatTrans.app X)).hom =
        (Scheme.Modules.pullbackComp b.left a.left).hom.app (V T X) ≫ (β R T (b ≫ a) X).hom)
    (gl : ∀ T : Over S0, (T ⟶ G) →
      (SheafOfModules.free (R := T.left.ringCatSheaf) I ≅
        SheafOfModules.free (R := T.left.ringCatSheaf) I))
    (gl_mul : ∀ (T : Over S0) (g g' : T ⟶ G),
      (gl T (g * g')).hom = (gl T g').hom ≫ (gl T g).hom)
    (gl_pull : ∀ (T T' : Over S0) (a : T' ⟶ T) (g : T ⟶ G),
      (Scheme.Modules.pullback a.left).map (gl T g).hom ≫
          (SheafOfModules.pullbackObjFreeIso a.left.toRingCatSheafHom I).hom =
        (SheafOfModules.pullbackObjFreeIso a.left.toRingCatSheafHom I).hom ≫
          (gl T' (a ≫ g)).hom)
    (gl_surj : ∀ (T : Over S0) (α : SheafOfModules.free (R := T.left.ringCatSheaf) I ≅
        SheafOfModules.free (R := T.left.ringCatSheaf) I),
      ∃! g : T ⟶ G, (gl T g).hom = α.hom)
    (u : F.obj ⟨op P⟩) (φu : SheafOfModules.free (R := P.left.ringCatSheaf) I ≅ V P u)
    (huniv : ∀ (T : Over S0) (X : F.obj ⟨op T⟩)
        (φ : SheafOfModules.free (R := T.left.ringCatSheaf) I ≅ V T X), ∃! p : T ⟶ P,
      ∃ f : (F.map p.op.toLoc).toFunctor.obj u ⟶ X,
        ((SheafOfModules.pullbackObjFreeIso p.left.toRingCatSheafHom I).symm ≪≫
          (Scheme.Modules.pullback p.left).mapIso φu ≪≫ β T P p u) ≪≫ t T _ _ f = φ)
    (hrigid : ∀ (T : Over S0) (X : F.obj ⟨op T⟩) (p : T ⟶ P)
        (f f' : (F.map p.op.toLoc).toFunctor.obj u ⟶ X),
      ((SheafOfModules.pullbackObjFreeIso p.left.toRingCatSheafHom I).symm ≪≫
          (Scheme.Modules.pullback p.left).mapIso φu ≪≫ β T P p u) ≪≫ t T _ _ f =
        ((SheafOfModules.pullbackObjFreeIso p.left.toRingCatSheafHom I).symm ≪≫
          (Scheme.Modules.pullback p.left).mapIso φu ≪≫ β T P p u) ≪≫ t T _ _ f' → f = f')
    (haction : ∀ (T : Over S0) (g : T ⟶ G) (p : T ⟶ P),
      ∃ f : (F.map (g • p).op.toLoc).toFunctor.obj u ⟶ (F.map p.op.toLoc).toFunctor.obj u,
        ((SheafOfModules.pullbackObjFreeIso (g • p).left.toRingCatSheafHom I).symm ≪≫
          (Scheme.Modules.pullback (g • p).left).mapIso φu ≪≫ β T P (g • p) u) ≪≫
            t T _ _ f =
          (gl T g).symm ≪≫
            ((SheafOfModules.pullbackObjFreeIso p.left.toRingCatSheafHom I).symm ≪≫
              (Scheme.Modules.pullback p.left).mapIso φu ≪≫ β T P p u))
    (hloc : ∀ (S : Over S0) (ξ : F.obj ⟨op S⟩) (x : S.left), ∃ U : S.left.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := U.toScheme.ringCatSheaf) I ≅
        (Scheme.Modules.pullback U.ι).obj (V S ξ))) :
    let frameAt {S E T : Over S0} (π : E ⟶ S) (W : S.left.Modules)
        (τ : SheafOfModules.free (R := E.left.ringCatSheaf) I ≅
          (Scheme.Modules.pullback π.left).obj W)
        (s : T ⟶ S) (l : T ⟶ E) (h : l ≫ π = s) :
        SheafOfModules.free (R := T.left.ringCatSheaf) I ≅ (Scheme.Modules.pullback s.left).obj W :=
      have he : l.left ≫ π.left = s.left := congrArg (fun k : T ⟶ S => k.left) h
      (SheafOfModules.pullbackObjFreeIso l.left.toRingCatSheafHom I).symm ≪≫
        (Scheme.Modules.pullback l.left).mapIso τ ≪≫
        (Scheme.Modules.pullbackComp l.left π.left).app W ≪≫
        (Scheme.Modules.pullbackCongr he).app W
    ∃ Θ : F.StrongTrans (quotientSlice G P),
      (∀ T : Over S0, (Θ.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
      ∀ S : Over S0,
        let Q := (Θ.app ⟨op S⟩).toFunctor
        ∃ τ : ∀ ξ : F.obj ⟨op S⟩, let q := Q.obj ξ
            SheafOfModules.free (R := q.E.left.ringCatSheaf) I ≅
              (Scheme.Modules.pullback q.π.left).obj (V S ξ),
          (∀ ξ, let q := Q.obj ξ
              letI : ModObj G q.E := q.act
              (∀ (T : Over S0) (s : T ⟶ S)
                  (φ : SheafOfModules.free (R := T.left.ringCatSheaf) I ≅
                    (Scheme.Modules.pullback s.left).obj (V S ξ)),
                ∃! l : T ⟶ q.E, ∃ h : l ≫ q.π = s, frameAt q.π (V S ξ) (τ ξ) s l h = φ) ∧
              (∀ (T : Over S0) (g : T ⟶ G) (l : T ⟶ q.E),
                ∃ h : (g • l) ≫ q.π = l ≫ q.π,
                  frameAt q.π (V S ξ) (τ ξ) _ (g • l) h =
                    (gl T g).symm ≪≫ frameAt q.π (V S ξ) (τ ξ) _ l rfl) ∧
              (∃ α : (F.map q.eps.op.toLoc).toFunctor.obj u ⟶
                  (F.map q.π.op.toLoc).toFunctor.obj ξ,
                (τ ξ).hom ≫ (β q.E S q.π ξ).hom =
                  (((SheafOfModules.pullbackObjFreeIso q.eps.left.toRingCatSheafHom I).symm ≪≫
                    (Scheme.Modules.pullback q.eps.left).mapIso φu ≪≫ β q.E P q.eps u) ≪≫
                      t q.E _ _ α).hom) ∧
              ∀ (p : S ⟶ P), ((F.map p.op.toLoc).toFunctor.obj u ⟶ ξ) →
                ∃ l : S ⟶ q.E, l ≫ q.π = 𝟙 S ∧ l ≫ q.eps = p) ∧
          ∀ {ξ ζ} (a : ξ ⟶ ζ),
            (τ ξ).hom ≫ (Scheme.Modules.pullback (Q.obj ξ).π.left).map (t S ξ ζ a).hom =
              (frameAt (Q.obj ζ).π (V S ζ) (τ ζ) _ (Q.map a).u (Q.map a).overT).hom := by
  intro frameAt
  let Fr : ∀ T : Over S0, F.obj ⟨op T⟩ → Type u := fun T X =>
    SheafOfModules.free (R := T.left.ringCatSheaf) I ≅ V T X
  let push : ∀ (T : Over S0) (X X' : F.obj ⟨op T⟩), (X ⟶ X') → Fr T X → Fr T X' :=
    fun T X X' f φ => φ ≪≫ t T X X' f
  let pull : ∀ (T' T : Over S0) (a : T' ⟶ T) (X : F.obj ⟨op T⟩), Fr T X →
      Fr T' ((F.map a.op.toLoc).toFunctor.obj X) := fun T' T a X φ =>
    (SheafOfModules.pullbackObjFreeIso a.left.toRingCatSheafHom I).symm ≪≫
      (Scheme.Modules.pullback a.left).mapIso φ ≪≫ β T' T a X
  have push_id : ∀ T X (φ : Fr T X), push T X X (𝟙 X) φ = φ := by
    intro T X φ
    exact (congrArg (fun k => φ ≪≫ k) (t_id T X)).trans (Iso.trans_refl _)
  have push_comp : ∀ T X X' X'' (f : X ⟶ X') (g : X' ⟶ X'') (φ : Fr T X),
      push T X X'' (f ≫ g) φ = push T X' X'' g (push T X X' f φ) := by
    intro T X X' X'' f g φ
    exact (congrArg (fun k => φ ≪≫ k) (t_comp T X X' X'' f g)).trans
      (Iso.trans_assoc _ _ _).symm
  have pull_push : ∀ T' T (a : T' ⟶ T) X X' (f : X ⟶ X') (φ : Fr T X),
      pull T' T a X' (push T X X' f φ) =
        push T' _ _ ((F.map a.op.toLoc).toFunctor.map f) (pull T' T a X φ) := by
    intro T' T a X X' f φ
    refine Iso.ext ?_
    exact framePull_map a.left I _ _ _ _ φ.hom (t T X X' f).hom (β T' T a X).hom
      (β T' T a X').hom _ (hN T' T a X X' f)
  have pull_comp : ∀ T'' T' T (a : T' ⟶ T) (b : T'' ⟶ T') X (φ : Fr T X),
      pull T'' T (b ≫ a) X φ =
        push T'' _ _ ((F.mapComp a.op.toLoc b.op.toLoc).inv.toNatTrans.app X)
          (pull T'' T' b _ (pull T' T a X φ)) := by
    intro T'' T' T a b X φ
    refine Iso.ext ?_
    exact framePull_comp a.left b.left I (V T X) (V T' ((F.map a.op.toLoc).toFunctor.obj X))
      _ _ (β T' T a X).hom (β T'' T' b ((F.map a.op.toLoc).toFunctor.obj X)).hom _
      (β T'' T (b ≫ a) X).hom φ.hom (hC T'' T' T a b X)
  let act : ∀ (T : Over S0) (X : F.obj ⟨op T⟩), (T ⟶ G) → Fr T X → Fr T X :=
    fun T X g φ => (gl T g).symm ≪≫ φ
  have act_mul : ∀ T X (g g' : T ⟶ G) (φ : Fr T X),
      act T X (g * g') φ = act T X g (act T X g' φ) := by
    intro T X g g' φ
    have h : gl T (g * g') = gl T g' ≪≫ gl T g := Iso.ext (gl_mul T g g')
    change (gl T (g * g')).symm ≪≫ φ = (gl T g).symm ≪≫ (gl T g').symm ≪≫ φ
    rw [h, Iso.trans_symm]
    exact Iso.trans_assoc _ _ _
  have push_act : ∀ T X X' (f : X ⟶ X') (g : T ⟶ G) (φ : Fr T X),
      push T X X' f (act T X g φ) = act T X' g (push T X X' f φ) := by
    intro T X X' f g φ
    exact Iso.trans_assoc _ _ _
  have pull_act : ∀ T' T (a : T' ⟶ T) X (g : T ⟶ G) (φ : Fr T X),
      pull T' T a X (act T X g φ) = act T' _ (a ≫ g) (pull T' T a X φ) := by
    intro T' T a X g φ
    refine Iso.ext ?_
    exact framePull_precomp a.left I _ _ (gl T g) (gl T' (a ≫ g)) φ.hom (β T' T a X).hom
      (gl_pull T T' a g)
  have torsor : ∀ T X (φ ψ : Fr T X), ∃! g : T ⟶ G, act T X g ψ = φ := fun T X φ ψ =>
    existsUnique_symm_trans_eq (gl T) (gl_surj T) φ ψ
  have hloc' : ∀ (S : Over S0) (ξ : F.obj ⟨op S⟩) (x : S.left), ∃ U : S.left.Opens, x ∈ U ∧
      Nonempty (Fr (Over.mk (U.ι ≫ S.hom))
        ((F.map (Over.homMk U.ι : Over.mk (U.ι ≫ S.hom) ⟶ S).op.toLoc).toFunctor.obj ξ)) := by
    intro S ξ x
    obtain ⟨U, hx, ⟨E⟩⟩ := hloc S ξ x
    exact ⟨U, hx, ⟨E ≪≫ β (Over.mk (U.ι ≫ S.hom)) S (Over.homMk U.ι) ξ⟩⟩
  obtain ⟨Θ, hΘ, hτ⟩ := framePresentation_exists (S0 := S0) (G := G) (P := P) F hG Fr push
    pull push_id push_comp pull_push pull_comp act act_mul push_act pull_act torsor u φu huniv
    hrigid haction hloc'
  refine ⟨Θ, hΘ, fun S => ?_⟩
  intro Q
  obtain ⟨τ', h1, h2, h3, h4⟩ := hτ S
  let τn : ∀ ξ : F.obj ⟨op S⟩,
      SheafOfModules.free (R := (Q.obj ξ).E.left.ringCatSheaf) I ≅
        (Scheme.Modules.pullback (Q.obj ξ).π.left).obj (V S ξ) :=
    fun ξ => τ' ξ ≪≫ (β (Q.obj ξ).E S (Q.obj ξ).π ξ).symm
  let tr : ∀ (ξ : F.obj ⟨op S⟩) (T : Over S0) (s : T ⟶ S) (l : T ⟶ (Q.obj ξ).E),
      l ≫ (Q.obj ξ).π = s → Fr T ((F.map s.op.toLoc).toFunctor.obj ξ) := fun ξ T s l h =>
    push T _ _ ((F.mapComp' (Q.obj ξ).π.op.toLoc l.op.toLoc s.op.toLoc
      (by subst h; rfl)).inv.toNatTrans.app ξ) (pull T _ l _ (τ' ξ))
  have K : ∀ (ξ : F.obj ⟨op S⟩) (T : Over S0) (s : T ⟶ S) (l : T ⟶ (Q.obj ξ).E)
      (h : l ≫ (Q.obj ξ).π = s),
      (frameAt (Q.obj ξ).π (V S ξ) (τn ξ) s l h).hom ≫ (β T S s ξ).hom =
        (tr ξ T s l h).hom := fun ξ T s l h =>
    frameRead_comp F I V t β hC (Q.obj ξ).π ξ (τ' ξ) s l h
  refine ⟨τn, fun ξ => ?_, fun {ξ ζ} a => ?_⟩
  · intro q
    letI : ModObj G q.E := q.act
    refine ⟨fun T s φ => ?_, fun T g l => ?_, ?_, fun p f => ?_⟩
    · exact existsUnique_frame_of_read
        (fun l h => (frameAt q.π (V S ξ) (τn ξ) s l h))
        (fun l h => tr ξ T s l h) (β T S s ξ) (fun l h => K ξ T s l h) (h1 ξ T s) φ
    · obtain ⟨h, hh⟩ := h2 ξ T g l
      refine ⟨h, Iso.ext ((cancel_mono (β T S (l ≫ q.π) ξ).hom).1 ?_)⟩
      refine (K ξ T _ (g • l) h).trans ((congrArg (fun k => k.hom) hh).trans ?_)
      exact (congrArg (fun k => (gl T g).inv ≫ k) (K ξ T _ l rfl).symm).trans
        (Category.assoc _ _ _).symm
    · obtain ⟨α, hα⟩ := h3 ξ
      refine ⟨α, ?_⟩
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (fun k => (τ' ξ).hom ≫ k)
        (β (Q.obj ξ).E S (Q.obj ξ).π ξ).inv_hom_id).trans ?_
      exact (Category.comp_id _).trans (congrArg Iso.hom hα).symm
    · exact frameSection_exists (S0 := S0) F Fr push pull push_id push_comp pull_push pull_comp
        u φu huniv ξ q.π q.eps (τ' ξ) (fun φ => (h1 ξ S (𝟙 S) φ).exists) (h3 ξ) p f
  · obtain ⟨h, hh⟩ := h4 ξ ζ a
    have K1 := K ζ (Q.obj ξ).E (Q.obj ξ).π (Q.map a).u (Q.map a).overT
    refine (cancel_mono (β (Q.obj ξ).E S (Q.obj ξ).π ζ).hom).1 ?_
    refine Eq.trans ?_ (K1.trans (congrArg (fun k => k.hom) hh)).symm
    refine (Category.assoc _ _ _).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun k => (τ' ξ).hom ≫ (β (Q.obj ξ).E S (Q.obj ξ).π ξ).inv ≫ k)
      (hN (Q.obj ξ).E S (Q.obj ξ).π ξ ζ a)).trans ?_
    exact congrArg (fun k => (τ' ξ).hom ≫ k)
      ((β (Q.obj ξ).E S (Q.obj ξ).π ξ).inv_hom_id_assoc _)

end HodgeAtoms.Stack
