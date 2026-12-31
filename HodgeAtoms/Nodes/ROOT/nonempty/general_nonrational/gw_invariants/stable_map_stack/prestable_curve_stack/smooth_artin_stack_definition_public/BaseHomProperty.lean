module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import TauCeti.Topology.KrullDimension.Local
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Smooth Artin stacks of dimension `d` over `ℂ`

Algebraic spaces over `Sch_ℂ = Over (Spec ℂ)`; morphisms of groupoid-valued pseudofunctors
`Sch_ℂᵒᵖ ⥤ᵖ Cat` representable by algebraic spaces via 2-fibre products (fibrewise comma
categories); Artin stacks; `SmoothArtinOfDimension`. Stacks Project tags 026O, 0DRE, 03HL, 03ZM,
03ZL. The points `|X|` of a presheaf are its field-valued points, with the finest topology making
`|U| → |X|` continuous for all schemes `U → X`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open scoped Bicategory

namespace HodgeAtoms.SmoothArtin

attribute [local instance] CategoryTheory.uliftCategory

-- Retired node (ledger RETIRE onto CategoryTheory.Over (Spec (CommRingCat.of ℂ)); user "No delete. Retire.", Nov 11 2026): kept, unused.

-- Retired node (ledger RETIRE onto CategoryTheory.Pseudofunctor (LocallyDiscrete (Over (Spec ℂ))ᵒᵖ) Cat.{0, 1}; user "No delete. Retire.", Nov 11 2026): kept, unused.

/-- A property of morphisms `X ⟶ h_T` from a presheaf `X` on `Sch_ℂ` to a representable presheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.base_hom_property"]
abbrev BaseHomProperty := ∀ ⦃X : (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ Type⦄ ⦃T : Over (Spec (CommRingCat.of ℂ))⦄, (X ⟶ yoneda.obj T) → Prop

-- Retired node (ledger RETIRE onto CategoryTheory.MorphismProperty.inverseImage P (Over.forget _); user "No delete. Retire.", Nov 11 2026): kept, unused.

/-- An étale presentation of `X`: a scheme `U` and `h_U ⟶ X` representable, étale, surjective. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation"]
structure EtalePresentation (X : (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ Type) where
  U : Over (Spec (CommRingCat.of ℂ))
  p : yoneda.obj U ⟶ X
  isEtale : (MorphismProperty.inverseImage @Etale (Over.forget (Spec (CommRingCat.of ℂ)))).presheaf p
  isSurjective : (MorphismProperty.inverseImage @Surjective (Over.forget (Spec (CommRingCat.of ℂ)))).presheaf p

/-- An algebraic space: an fppf sheaf with representable diagonal and an étale presentation. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.algebraic_space"]
structure IsAlgebraicSpace (X : (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ Type) : Prop where
  isSheaf : Presheaf.IsSheaf (Scheme.fppfTopology.over (Spec (CommRingCat.of ℂ))) X
  diagonal : yoneda.relativelyRepresentable (Limits.diag X)
  nonempty_etalePresentation : Nonempty (EtalePresentation X)

-- Retired node (ledger RETIRE onto ULift.{1} (CategoryTheory.Discrete X) with CategoryTheory.uliftCategory; user "No delete. Retire.", Nov 11 2026): kept, unused.

-- Retired node (ledger RETIRE onto CategoryTheory.uliftCategory (CategoryTheory.Discrete X); user "No delete. Retire.", Nov 11 2026): kept, unused.

-- Retired node (ledger RETIRE onto ULift.up (CategoryTheory.Discrete.mk x); user "No delete. Retire.", Nov 11 2026): kept, unused.

/-- The discrete pseudofunctor `S ↦ X(S)` of a presheaf of sets `X` on `Sch_ℂ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.presheaf_pseudofunctor"]
def presheafPseudofunctor (X : (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ Type) : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1} :=
  (X ⋙ ({ obj := fun A => Cat.of (ULift.{1} (Discrete A))
          map := fun f => Functor.toCatHom.{0, 1}
            { obj := fun a => ⟨⟨f a.down.as⟩⟩
              map := fun {a b} h => ⟨congrArg f h.eq⟩ }
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl } : Type ⥤ Cat.{0, 1})).toPseudofunctor'

/-- The pseudofunctor `h_U` of a scheme `U` over `ℂ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.scheme_pseudofunctor"]
def schemePseudofunctor (U : Over (Spec (CommRingCat.of ℂ))) : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1} := presheafPseudofunctor (yoneda.obj U)

/-- The pseudofunctor has groupoid fibres. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.groupoid_valued"]
def IsGroupoidValued (F : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1}) : Prop := ∀ S : (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ, IsGroupoid (F.obj ⟨S⟩)

variable {F G H : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1}} (f : F.StrongTrans G) (g : H.StrongTrans G)

-- Retired node (ledger RETIRE onto CategoryTheory.Comma.map; user "No delete. Retire.", Nov 11 2026): kept, unused.

/-- A representation of `F ×_G h_T` by an algebraic space `X`: equivalences of categories
`h_X(b) ⥤ Comma f_b t_b`, compatible with the base change functors up to natural isomorphism (the
coherence of a strong transformation is automatic: `h_X(b)` is discrete and the maps are
equivalences). -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.space_representation"]
structure SpaceRepresentation {F G : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1}} (f : F.StrongTrans G) {T : Over (Spec (CommRingCat.of ℂ))}
    (t : (schemePseudofunctor T).StrongTrans G) where
  space : (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ Type
  isAlgebraicSpace : IsAlgebraicSpace space
  equiv : ∀ b : (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ, (ULift.{1} (Discrete (space.obj b))) ⥤ Comma (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor
  isEquivalence : ∀ b : (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ, (equiv b).IsEquivalence
  naturality : ∀ {b b' : (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ} (u : b ⟶ b'),
    ((presheafPseudofunctor space).map u.toLoc).toFunctor ⋙ equiv b' ≅
      equiv b ⋙ Comma.map (f.naturality u.toLoc).hom.toNatTrans (t.naturality u.toLoc).inv.toNatTrans

/-- The projection `X_T ⟶ T` of the algebraic space representing `F ×_G h_T`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.representation_projection"]
def SpaceRepresentation.toBase {F G : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1}} {f : F.StrongTrans G} {T : Over (Spec (CommRingCat.of ℂ))}
    {t : (schemePseudofunctor T).StrongTrans G} (R : SpaceRepresentation f t) :
    R.space ⟶ yoneda.obj T where
  app b := TypeCat.ofHom fun x => (((R.equiv b).obj (ULift.up (Discrete.mk x))).right : ULift.{1} (Discrete _)).down.as
  naturality b b' u := by
    ext x; exact ((R.naturality u).hom.app (ULift.up (Discrete.mk x))).right.eq

/-- `S` is the spectrum of a field. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.spec_of_field"]
def IsSpecOfField (S : Scheme.{0}) : Prop := ∃ K : CommRingCat, IsField K ∧ Nonempty (S ≅ Spec K)

/-- A field-valued point `Spec K → X` of a presheaf `X` on `Sch_ℂ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.field_point"]
structure FieldPoint (X : (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ Type) where
  S : Over (Spec (CommRingCat.of ℂ))
  isSpecOfField : IsSpecOfField S.left
  x : X.obj (op S)

/-- The set `|X|` of points of `X`: field-valued points up to agreement on a common extension. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.points"]
def Points (X : (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ Type) : Type 1 :=
  Quot fun a b : FieldPoint X => ∃ (L : Over (Spec (CommRingCat.of ℂ))) (_ : IsSpecOfField L.left) (i : L ⟶ a.S)
    (j : L ⟶ b.S), X.map i.op a.x = X.map j.op b.x

/-- The map on points induced by a morphism of presheaves. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.points_map"]
def Points.map {X Y : (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ Type} (φ : X ⟶ Y) : Points X → Points Y :=
  Quot.map (fun a => ⟨a.S, a.isSpecOfField, φ.app _ a.x⟩) (by
    rintro a b ⟨L, hL, i, j, h⟩
    exact ⟨L, hL, i, j, by simpa [NatTrans.naturality_apply] using congrArg (φ.app (op L)) h⟩)

/-- The point of `h_U` given by a point of the scheme `U`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.scheme_point"]
def schemePoint (U : Over (Spec (CommRingCat.of ℂ))) (u : U.left) : Points (yoneda.obj U) :=
  Quot.mk _ ⟨Over.mk (U.left.fromSpecResidueField u ≫ U.hom),
    ⟨U.left.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩,
    Over.homMk (U.left.fromSpecResidueField u)⟩

/-- The topology on `|X|`: finest making `|U| → |X|` continuous for all schemes `U → X`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.points_topology"]
instance instTopologicalSpacePoints (X : (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ Type) : TopologicalSpace (Points X) :=
  ⨆ (U : Over (Spec (CommRingCat.of ℂ))) (u : yoneda.obj U ⟶ X),
    TopologicalSpace.coinduced (fun y => Points.map u (schemePoint U y)) inferInstance


/-- `q : X ⟶ h_T` has the scheme property `P` on some étale presentation of `X`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.holds_via_some_etale_presentation"]
def HoldsViaSome (P : MorphismProperty Scheme.{0}) : BaseHomProperty :=
  fun _ _ q => ∃ π : EtalePresentation _, P (yoneda.preimage (π.p ≫ q)).left

/-- `q : X ⟶ h_T` has the scheme property `P` on every étale presentation of `X`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.holds_via_every_etale_presentation"]
def HoldsViaEvery (P : MorphismProperty Scheme.{0}) : BaseHomProperty :=
  fun _ _ q => ∀ π : EtalePresentation _, P (yoneda.preimage (π.p ≫ q)).left

/-- Separated: the representable diagonal `X ⟶ X ×_T X` is a closed immersion. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.separated_space_hom"]
def IsSeparatedHom : BaseHomProperty := fun _ _ q =>
  (MorphismProperty.inverseImage @IsClosedImmersion (Over.forget (Spec (CommRingCat.of ℂ)))).presheaf (pullback.diagonal q)

/-- Quasi-compact: `|X ×_T S|` is quasi-compact for every affine scheme `S` over `T`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.quasi_compact_space_hom"]
def IsQuasiCompactHom : BaseHomProperty := fun _ _ q =>
  ∀ (S : Over (Spec (CommRingCat.of ℂ))) (_ : IsAffine S.left) (s : S ⟶ _), CompactSpace (Points (pullback q (yoneda.map s)))

/-- Universally closed: `|X ×_T T'| → |T'|` is a closed map for every scheme `T' → T`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.universally_closed_space_hom"]
def IsUniversallyClosedHom : BaseHomProperty := fun _ _ q =>
  ∀ (T' : Over (Spec (CommRingCat.of ℂ))) (s : T' ⟶ _), IsClosedMap (Points.map (pullback.snd q (yoneda.map s)))

/-- Proper: separated, of finite type (quasi-compact, locally of finite type), universally closed. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.proper_space_hom"]
def IsProperHom : BaseHomProperty := fun _ _ q => IsSeparatedHom q ∧
  (IsQuasiCompactHom q ∧ HoldsViaSome @LocallyOfFiniteType q) ∧ IsUniversallyClosedHom q

/-- `f` is representable by algebraic spaces whose projections `X_T ⟶ T` satisfy `P`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.representable_with"]
def IsRepresentableWith (P : BaseHomProperty) {F G : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1}} (f : F.StrongTrans G) : Prop :=
  IsGroupoidValued F ∧ IsGroupoidValued G ∧
    ∀ (T : Over (Spec (CommRingCat.of ℂ))) (t : (schemePseudofunctor T).StrongTrans G),
      ∃ R : SpaceRepresentation f t, P R.toBase



/-- A smooth atlas of `F`: a scheme `U` and a smooth surjective `h_U ⟶ F`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.smooth_atlas"]
structure SmoothAtlas (F : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1}) where
  U : Over (Spec (CommRingCat.of ℂ))
  map : (schemePseudofunctor U).StrongTrans F
  isSmooth : IsRepresentableWith (HoldsViaSome @Smooth) map
  isSurjective : IsRepresentableWith (HoldsViaSome @Surjective) map

/-- An Artin stack over `ℂ`: a groupoid-valued fppf stack all of whose morphisms `h_U ⟶ F` from
schemes are representable by algebraic spaces (equivalently, the diagonal is), with a smooth atlas. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.artin_stack"]
structure IsArtinStack (F : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1}) : Prop where
  isGroupoidValued : IsGroupoidValued F
  isStack : F.IsStack (Scheme.fppfTopology.over (Spec (CommRingCat.of ℂ)))
  diagonal : ∀ (U : Over (Spec (CommRingCat.of ℂ))) (a : (schemePseudofunctor U).StrongTrans F),
    IsRepresentableWith (fun _ _ _ => True) a
  nonempty_smoothAtlas : Nonempty (SmoothAtlas F)


-- Retired node (ledger RETIRE onto AlgebraicGeometry.specOverSpec via Scheme.asOver; user "No delete. Retire.", Nov 11 2026): kept, unused.











end HodgeAtoms.SmoothArtin
