module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_points
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion

/-! # A piece of a family, and the stacks of sections

Let `φ` be a map of families of schemes over `Q`. The stack of sections of the source maps to that of the
target, and over a chart of the target this map is `φ`. -/

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

variable {Q U W : StackInGroupoids.{u}} {π : U.toSchPseudofunctor ⟶ Q.toSchPseudofunctor}
  {ρ : W.toSchPseudofunctor ⟶ Q.toSchPseudofunctor}
  {K P : CoGrothendieck Q.toSchPseudofunctor ⥤ Scheme.{u}} {b : ∀ z, K.obj z ⟶ z.base}
  {h : ∀ {z w : CoGrothendieck Q.toSchPseudofunctor} (f : z ⟶ w),
    IsPullback (K.map f) (b z) (b w) f.base}
  {b' : ∀ z, P.obj z ⟶ z.base}
  {h' : ∀ {z w : CoGrothendieck Q.toSchPseudofunctor} (f : z ⟶ w),
    IsPullback (P.map f) (b' z) (b' w) f.base}

set_option quotPrecheck false in
/-- The object of `Q` over `T` given by a map from `T`. -/
local notation "top(" a "," T ")" =>
  Prefunctor.obj (Functor.toPrefunctor (CoGrothendieck.map a)) (CoGrothendieck.mk T
    (⟨⟨𝟙 T⟩⟩ : (StackInGroupoids.toSchPseudofunctor (schemeStack T)).obj ⟨op T⟩))

/-- A section pulled back along an arrow, followed by the map of families of an equal arrow. -/
private theorem section_comp_of_eq {z w : CoGrothendieck Q.toSchPseudofunctor} {f g : z ⟶ w} (e : f = g)
    {s : (sectionPresheaf K b h).obj (op w)} {p : (sectionPresheaf K b h).obj (op z)}
    (hp : (sectionPresheaf K b h).map f.op s = p) : p.1 ≫ K.map g = f.base ≫ s.1 := by
  subst e hp
  exact sectionPresheaf_map_comp K b h _ _

/-- The section of `K` that a map of families gives at an object of the stack of sections of `P`. -/
private def pushSection (B : SectionStack P b' h' ρ) (φ : P ⟶ K) (hφ : ∀ z, φ.app z ≫ b z = b' z)
    (w : CoGrothendieck W.toSchPseudofunctor) :
    (sectionPresheaf K b h).obj (op ((CoGrothendieck.map ρ).obj w)) :=
  ⟨(B.point w).1 ≫ φ.app _, by rw [Category.assoc, hφ, (B.point w).2]⟩

private theorem pushSection_natural (B : SectionStack P b' h' ρ) (φ : P ⟶ K)
    (hφ : ∀ z, φ.app z ≫ b z = b' z) {z w : CoGrothendieck W.toSchPseudofunctor} (k : z ⟶ w) :
    (sectionPresheaf K b h).map ((CoGrothendieck.map ρ).map k).op (pushSection (h := h) B φ hφ w) =
      pushSection (h := h) B φ hφ z := by
  refine sectionPresheaf_map_eq K b h _ _ _ ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (φ.naturality _).symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.app _) (B.point_comp k)).trans ?_)
  exact Category.assoc _ _ _

/-- **The map of stacks of sections of a map of families.** -/
theorem SectionStack.exists_pushforward (A : SectionStack K b h π) (B : SectionStack P b' h' ρ)
    (φ : P ⟶ K) (hφ : ∀ z, φ.app z ≫ b z = b' z) :
    ∃ (l : W.toSchPseudofunctor ⟶ U.toSchPseudofunctor) (ε : l ≫ π ≅ ρ),
      ∀ w : CoGrothendieck W.toSchPseudofunctor,
        (A.point ((CoGrothendieck.map l).obj w)).1 ≫ K.map ((coGrothendieckMapIso ε).hom.app w) =
          (B.point w).1 ≫ φ.app _ := by
  obtain ⟨l, ε, hl⟩ := A.exists_map ρ (pushSection (h := h) B φ hφ) (pushSection_natural B φ hφ)
  refine ⟨l, ε, fun w => ?_⟩
  exact (section_comp_of_eq (coGrothendieckMapIso_hom_app ε w).symm (hl w.base w.fiber)).trans
    (Category.id_comp _)

section Piece
variable (A : SectionStack K b h π) (φ : P ⟶ K)

/-- The family over the stack of sections of `K` whose member at a section `s` is the part of the source of
`φ` that lies over `s`. -/
private noncomputable def piece : CoGrothendieck U.toSchPseudofunctor ⥤ Scheme.{u} where
  obj w := pullback (A.point w).1 (φ.app ((CoGrothendieck.map π).obj w))
  map {w w'} f := pullback.map _ _ _ _ f.base (P.map ((CoGrothendieck.map π).map f))
    (K.map ((CoGrothendieck.map π).map f)) (A.point_comp f) (φ.naturality _).symm
  map_id w := by
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, Category.id_comp]
      exact Category.comp_id _
    · rw [pullback.lift_snd, CategoryTheory.Functor.map_id, P.map_id, Category.id_comp]
      exact Category.comp_id _
  map_comp f g := by
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        Category.assoc]
      rfl
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        Category.assoc, CategoryTheory.Functor.map_comp, P.map_comp]

private noncomputable def pieceBase (w : CoGrothendieck U.toSchPseudofunctor) :
    (piece A φ).obj w ⟶ w.base := pullback.fst _ _

private noncomputable def pieceMap (w : CoGrothendieck U.toSchPseudofunctor) :
    (piece A φ).obj w ⟶ P.obj ((CoGrothendieck.map π).obj w) := pullback.snd _ _

private theorem piece_isPullback (w : CoGrothendieck U.toSchPseudofunctor) :
    IsPullback (pieceMap A φ w) (pieceBase A φ w) (φ.app _) (A.point w).1 :=
  (IsPullback.of_hasPullback _ _).flip

private theorem piece_map_base {w w' : CoGrothendieck U.toSchPseudofunctor} (f : w ⟶ w') :
    (piece A φ).map f ≫ pieceBase A φ w' = pieceBase A φ w ≫ f.base := pullback.lift_fst _ _ _

private theorem piece_map_map {w w' : CoGrothendieck U.toSchPseudofunctor} (f : w ⟶ w') :
    (piece A φ).map f ≫ pieceMap A φ w' =
      pieceMap A φ w ≫ P.map ((CoGrothendieck.map π).map f) := pullback.lift_snd _ _ _

include h' in
private theorem piece_cartesian (hφ : ∀ z, φ.app z ≫ b z = b' z)
    {w w' : CoGrothendieck U.toSchPseudofunctor} (f : w ⟶ w') :
    IsPullback ((piece A φ).map f) (pieceBase A φ w) (pieceBase A φ w') f.base := by
  let g := (CoGrothendieck.map π).map f
  have e : IsPullback (P.map g) (φ.app _) (φ.app _) (K.map g) := by
    refine IsPullback.of_bot (v₂₁ := b _) (v₂₂ := b _) ?_ (φ.naturality g) (h g)
    rw [hφ, hφ]
    exact h' g
  have o := (piece_isPullback A φ w).paste_horiz e
  rw [← piece_map_map, A.point_comp f] at o
  exact IsPullback.of_right o (piece_map_base A φ f) (piece_isPullback A φ w')

/-- The stack of sections of the source of `φ` is, over the stack of sections of the target, the stack of
sections of this family. -/
private theorem exists_pieceStack (B : SectionStack P b' h' ρ) (hφ : ∀ z, φ.app z ≫ b z = b' z)
    (l : W.toSchPseudofunctor ⟶ U.toSchPseudofunctor) (ε : l ≫ π ≅ ρ)
    (hl : ∀ w : CoGrothendieck W.toSchPseudofunctor,
      (A.point ((CoGrothendieck.map l).obj w)).1 ≫ K.map ((coGrothendieckMapIso ε).hom.app w) =
        (B.point w).1 ≫ φ.app _) :
    Nonempty (SectionStack (piece A φ) (pieceBase A φ) (piece_cartesian (h' := h') A φ hφ) l) := by
  let E := coGrothendieckMapIso ε
  let i (w : CoGrothendieck W.toSchPseudofunctor) := E.inv.app w
  have Pi (w) : P.map (i w) ≫ P.map (E.hom.app w) = 𝟙 _ := by
    rw [← P.map_comp, Iso.inv_hom_id_app, P.map_id]
  have Pi' (w) : P.map (E.hom.app w) ≫ P.map (i w) = 𝟙 _ := by
    rw [← P.map_comp, Iso.hom_inv_id_app, P.map_id]
  have hi (w) : 𝟙 _ ≫ (A.point ((CoGrothendieck.map l).obj w)).1 =
      ((B.point w).1 ≫ P.map (i w)) ≫ φ.app _ := by
    have c : K.map (E.hom.app w) ≫ K.map (i w) = 𝟙 _ :=
      (K.map_comp _ _).symm.trans ((congrArg (fun q => K.map q) (E.hom_inv_id_app w)).trans (K.map_id _))
    refine (Category.id_comp _).trans (Eq.symm ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (φ.naturality _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ K.map (i w)) (hl w).symm).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) c).trans (Category.comp_id _))
  let s (w) : w.base ⟶ (piece A φ).obj ((CoGrothendieck.map l).obj w) :=
    (piece_isPullback A φ _).lift ((B.point w).1 ≫ P.map (i w)) (𝟙 _) (hi w).symm
  have s_map (w) : s w ≫ pieceMap A φ _ = (B.point w).1 ≫ P.map (i w) :=
    (piece_isPullback A φ _).lift_fst _ _ _
  have s_base (w) : s w ≫ pieceBase A φ _ = 𝟙 _ := (piece_isPullback A φ _).lift_snd _ _ _
  let e {R : Scheme.{u}} (x : W.toSchPseudofunctor.obj ⟨op R⟩) :
      (π.app ⟨op R⟩).toFunctor.obj ((l.app ⟨op R⟩).toFunctor.obj x) ≅
        (ρ.app ⟨op R⟩).toFunctor.obj x :=
    { hom := (ε.hom.as.app ⟨op R⟩).toNatTrans.app x
      inv := (ε.inv.as.app ⟨op R⟩).toNatTrans.app x
      hom_inv_id := congrArg (fun m => (m.as.app ⟨op R⟩).toNatTrans.app x) ε.hom_inv_id
      inv_hom_id := congrArg (fun m => (m.as.app ⟨op R⟩).toNatTrans.app x) ε.inv_hom_id }
  have hE {R : Scheme.{u}} (x : W.toSchPseudofunctor.obj ⟨op R⟩) :
      E.hom.app (CoGrothendieck.mk R x) = (CoGrothendieck.ι _ R).map (e x).hom :=
    coGrothendieckMapIso_hom_app ε _
  have iE {R : Scheme.{u}} (x : W.toSchPseudofunctor.obj ⟨op R⟩) :
      i (CoGrothendieck.mk R x) = (CoGrothendieck.ι _ R).map (e x).inv := by
    refine (cancel_mono (E.hom.app (CoGrothendieck.mk R x))).1 ((E.inv_hom_id_app _).trans (Eq.symm ?_))
    refine (congrArg (_ ≫ ·) (hE x)).trans (((CoGrothendieck.ι _ R).map_comp _ _).symm.trans ?_)
    exact (congrArg (fun q => (CoGrothendieck.ι _ R).map q) (e x).inv_hom_id).trans
      ((CoGrothendieck.ι _ R).map_id _)
  refine Exists.elim (exists_sectionStack_of_points (piece A φ) (pieceBase A φ)
    (piece_cartesian (h' := h') A φ hφ) l s s_base ?_ ?_ ?_) (fun S _ => ⟨S⟩)
  · intro w w' f
    have n := E.inv.naturality f
    refine (piece_isPullback A φ _).hom_ext ?_ ?_
    · rw [Category.assoc, piece_map_map, ← Category.assoc, s_map, Category.assoc, ← P.map_comp,
        Category.assoc, s_map, ← Category.assoc, ← B.point_comp f, Category.assoc, ← P.map_comp, n,
        coGrothendieck_map_comp_map]
    · rw [Category.assoc, piece_map_base, ← Category.assoc, s_base, Category.assoc, s_base,
        Category.id_comp, Category.comp_id]
      rfl
  · intro R x y θ hθ
    let θ' := (e x).inv ≫ (π.app ⟨op R⟩).toFunctor.map θ ≫ (e y).hom
    have m : ((B.point (CoGrothendieck.mk R x)).1 ≫ P.map (i _)) ≫
        P.map ((CoGrothendieck.ι _ R).map ((π.app ⟨op R⟩).toFunctor.map θ)) =
          (B.point (CoGrothendieck.mk R y)).1 ≫ P.map (i _) := by
      refine (congrArg (fun q => ((B.point (CoGrothendieck.mk R x)).1 ≫ P.map (i _)) ≫ P.map q)
        (coGrothendieck_map_ι_map π R θ).symm).trans ?_
      refine (congrArg (· ≫ P.map ((CoGrothendieck.map π).map ((CoGrothendieck.ι _ R).map θ)))
        (s_map (CoGrothendieck.mk R x)).symm).trans ?_
      refine (Category.assoc _ _ _).trans ((congrArg (s (CoGrothendieck.mk R x) ≫ ·)
        (piece_map_map A φ ((CoGrothendieck.ι _ R).map θ)).symm).trans ?_)
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pieceMap A φ _) hθ).trans (s_map (CoGrothendieck.mk R y)))
    obtain ⟨f, hf, hu⟩ := B.exists_vertical (x := x) (y := y) θ' (by
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
        CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
        ← Category.assoc, ← Category.assoc]
      refine (congrArg (fun q => (((B.point (CoGrothendieck.mk R x)).1 ≫ P.map q) ≫
        P.map ((CoGrothendieck.ι _ R).map ((π.app ⟨op R⟩).toFunctor.map θ))) ≫
          P.map ((CoGrothendieck.ι _ R).map (e y).hom)) (iE x).symm).trans ?_
      refine (congrArg (· ≫ P.map ((CoGrothendieck.ι _ R).map (e y).hom)) m).trans ?_
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))
      exact (congrArg (fun q => P.map (i (CoGrothendieck.mk R y)) ≫ P.map q) (hE y).symm).trans (Pi _))
    have key (g : x ⟶ y) : (π.app ⟨op R⟩).toFunctor.map ((l.app ⟨op R⟩).toFunctor.map g) ≫ (e y).hom =
        (e x).hom ≫ (ρ.app ⟨op R⟩).toFunctor.map g := (ε.hom.as.app ⟨op R⟩).toNatTrans.naturality g
    refine ⟨f, (A.exists_vertical _ (A.point_vertical θ)).unique ?_ rfl, fun g hg => hu g ?_⟩
    · refine (cancel_mono (e y).hom).1 ((key f).trans ?_)
      rw [hf, Iso.hom_inv_id_assoc]
    · refine (cancel_epi (e x).hom).1 ((key g).symm.trans ?_)
      rw [Iso.hom_inv_id_assoc]
      exact congrArg (fun q => (π.app ⟨op R⟩).toFunctor.map q ≫ (e y).hom) hg
  · intro R m s₀ hs₀
    have := U.isGroupoid
    have hφ₀ : (s₀ ≫ pieceMap A φ _) ≫ φ.app _ = (A.point (CoGrothendieck.mk R m)).1 := by
      rw [Category.assoc, (piece_isPullback A φ _).w, ← Category.assoc, hs₀]
      exact Category.id_comp _
    obtain ⟨u, θ, hu⟩ := B.exists_point R ((π.app ⟨op R⟩).toFunctor.obj m)
      ⟨s₀ ≫ pieceMap A φ (CoGrothendieck.mk R m), by
        refine (congrArg (_ ≫ ·) (hφ _).symm).trans ((Category.assoc _ _ _).symm.trans ?_)
        exact (congrArg (· ≫ b _) hφ₀).trans (A.point _).2⟩
    have hu' : (s₀ ≫ pieceMap A φ (CoGrothendieck.mk R m)) ≫
        P.map ((CoGrothendieck.ι _ R).map θ.hom) = (B.point (CoGrothendieck.mk R u)).1 :=
      (congrArg (fun q => q.1 ≫ P.map ((CoGrothendieck.ι _ R).map θ.hom)) hu).symm.trans
        ((sectionPresheaf_map_comp P b' h' _ _).trans (Category.id_comp _))
    have hψ : (s₀ ≫ pieceMap A φ (CoGrothendieck.mk R m)) ≫
        P.map ((CoGrothendieck.ι _ R).map (θ.hom ≫ (e u).inv)) =
          (B.point (CoGrothendieck.mk R u)).1 ≫ P.map (i _) := by
      rw [CategoryTheory.Functor.map_comp, P.map_comp, ← Category.assoc, hu']
      exact congrArg (fun q => (B.point (CoGrothendieck.mk R u)).1 ≫ P.map q) (iE u).symm
    obtain ⟨f, hf, -⟩ := A.exists_vertical (x := m) (y := (l.app ⟨op R⟩).toFunctor.obj u)
      (θ.hom ≫ (e u).inv) (by
        rw [← hφ₀]
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (φ.naturality _).symm).trans ?_)
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.app _) hψ).trans ?_)
        exact (hi (CoGrothendieck.mk R u)).symm.trans (Category.id_comp _))
    refine ⟨u, asIso f, (piece_isPullback A φ _).hom_ext ?_ ?_⟩
    · refine (Category.assoc _ _ _).trans ((congrArg (s₀ ≫ ·) (piece_map_map A φ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (hψ.trans (s_map _).symm))
      refine congrArg (fun q => (s₀ ≫ pieceMap A φ (CoGrothendieck.mk R m)) ≫ P.map q) ?_
      exact (coGrothendieck_map_ι_map π R f).trans (congrArg _ hf)
    · refine (Category.assoc _ _ _).trans ((congrArg (s₀ ≫ ·) (piece_map_base A φ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hs₀).trans ?_)
      exact (Category.id_comp _).trans (s_base (CoGrothendieck.mk R u)).symm

end Piece

/-- **The chart of a piece.** Let `v` be the chart, by the member of `K` at an object of `Q` over `T`, of the
stack of sections of `K`. Over this chart the map from the stack of sections of `P` is the map `φ` from the
member of `P` at the same object. -/
theorem SectionStack.exists_piece_square (A : SectionStack K b h π) (B : SectionStack P b' h' ρ)
    (φ : P ⟶ K) (hφ : ∀ z, φ.app z ≫ b z = b' z)
    (l : W.toSchPseudofunctor ⟶ U.toSchPseudofunctor) (ε : l ≫ π ≅ ρ)
    (hl : ∀ w : CoGrothendieck W.toSchPseudofunctor,
      (A.point ((CoGrothendieck.map l).obj w)).1 ≫ K.map ((coGrothendieckMapIso ε).hom.app w) =
        (B.point w).1 ≫ φ.app _) {z : CoGrothendieck Q.toSchPseudofunctor}
    (v : (schemeStack (K.obj z)).toSchPseudofunctor ⟶ U.toSchPseudofunctor)
    (k : (CoGrothendieck.map π).obj top(v,(K.obj z)) ⟶ z)
    (hk : (A.point top(v,(K.obj z))).1 ≫ K.map k = 𝟙 _) :
    ∃ q : (schemeStack (P.obj z)).toSchPseudofunctor ⟶ W.toSchPseudofunctor,
      IsTwoCartesian q (schemeStackMap (φ.app z)) l v := by
  obtain ⟨S⟩ := exists_pieceStack (h' := h') A φ B hφ l ε hl
  have e : IsPullback (P.map k) (φ.app _) (φ.app _) (K.map k) := by
    refine IsPullback.of_bot (v₂₁ := b _) (v₂₂ := b _) ?_ (φ.naturality k) (h k)
    rw [hφ, hφ]
    exact h' k
  have o := (piece_isPullback A φ top(v,(K.obj z))).paste_horiz e
  have : IsIso ((A.point top(v,(K.obj z))).1 ≫ K.map k) := by
    rw [hk]
    exact IsIso.id _
  have : IsIso (pieceMap A φ top(v,(K.obj z)) ≫ P.map k) := o.isIso_fst_of_isIso
  obtain ⟨q, hq, -⟩ := S.exists_chart v (inv (pieceMap A φ top(v,(K.obj z)) ≫ P.map k)) (φ.app z) (by
    rw [IsIso.inv_comp_eq, o.w]
    exact ((congrArg (_ ≫ ·) hk).trans (Category.comp_id _)).symm)
  exact ⟨q, hq⟩

end HodgeAtoms.Stack
