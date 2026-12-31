module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell_witness
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.cell_map_and_bidual
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientProjection
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.action
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.section_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.character_line_trivial_action
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.atlas_map_descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.cell_conjugation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.carrier_laws.face_points
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.cell_character
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.label_character
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.monomial_character
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.section_smul_laws

/-! # The cell of a trivial torus quotient on twists by character lines -/

public section

open CategoryTheory Opposite AlgebraicGeometry CategoryTheory.Limits TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local irreducible] stackActionQuotientSlicePresentation
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k]

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "S" => Spec (CommRingCat.of k)
local notation "G" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))
local notation "T" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1))

/-- The unit by which a character acts at the point of the torus given by a label is the pullback
of the monomial of the character along the torus component of the label. -/
theorem charUnit_labelledCell (F : FppfSliceStack (Spec (CommRingCat.of k))) (e : T ≅ G)
    (χ : ULift.{0} (Fin 1) →₀ ℤ) (V : Scheme.{0})
    (b : (OnBase F).X.toSchPseudofunctor.obj ⟨op V⟩)
    (a) (i : ((schemeOverStack (T).X).toBase.app ⟨op V⟩).toFunctor.obj a ≅
      ((OnBase F).toBase.app ⟨op V⟩).toFunctor.obj b) :
    ∃ (x : V ⟶ Spec (CommRingCat.of k)) (hx : Over.mk x = b.1.base),
      (charUnit e.symm χ (eqToHom hx ≫ ((yonedaGrp.map e.hom).app (op b.1.base)).hom
        (sliceExtensionActionGroupPoint F.property.1 F.property.2 V ⟨a, b, i⟩))).val =
      Scheme.Γ.map (show V ⟶ (T).X.left from a.down.as).op
        (splitTorusMonomial S (fun i : Fin 1 => χ ⟨i⟩)) := by
  have hp := groupPoint_left F T (⟨V, b⟩ : (OnBase F).X.toSchPseudofunctor.CoGrothendieck) ⟨a, i⟩
  obtain ⟨⟨⟨U, ⟨⟨⟩⟩, fU⟩, ξ⟩, hleft⟩ := b
  change U = V at hleft
  subst hleft
  refine ⟨fU, rfl, ?_⟩
  rw [charUnit_eq_splitTorusMonomial]
  let pt : Over.mk fU ⟶ (T).X := sliceExtensionActionGroupPoint F.property.1 F.property.2 U
    ⟨a, ⟨⟨⟨U, ⟨⟨⟩⟩, fU⟩, ξ⟩, rfl⟩, i⟩
  have h₁ : (𝟙 (Over.mk fU) ≫ pt ≫ e.hom.hom.hom) ≫ e.inv.hom.hom = pt := by
    have h : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 (T).X :=
      congrArg (fun f : T ⟶ T => f.hom.hom) e.hom_inv_id
    rw [Category.id_comp, Category.assoc, h, Category.comp_id]
  have h₂ : pt.left = a.down.as := hp.trans (Category.id_comp _)
  exact congrArg (fun f : U ⟶ (T).X.left => Scheme.Γ.map f.op
    (splitTorusMonomial S (fun i : Fin 1 => χ ⟨i⟩))) ((congrArg (fun f => f.left) h₁).trans h₂)


/-- The component of a cell at a point is the component of its isoApp at that point. -/
theorem cellAt_eq_isoAppComponent.{u} {P F Q : StackInGroupoids.{u}} {t : StackInGroupoids.Hom F Q}
    {p a : StackInGroupoids.Hom P F} (c : (p ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ a ≫ t)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : P.toSchPseudofunctor.obj V) :
    cellAt c.hom V x = (Pseudofunctor.StrongTrans.isoApp c V).hom.toNatTrans.app x :=
  congrArg (fun k => k.toNatTrans.app x) (Pseudofunctor.StrongTrans.isoApp_hom c V).symm

/-- If two cells are heterogeneously equal over an equality of their right-hand pseudofunctors,
their components at a point are equal after casting along that equality. -/
theorem cellAt_eq_cast_of_heq.{u} {P F Q : StackInGroupoids.{u}} {t : StackInGroupoids.Hom F Q}
    {p a a' : StackInGroupoids.Hom P F} (ha : a = a')
    (c : (p ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ a ≫ t)
    (c' : (p ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ a' ≫ t) (h : HEq c c')
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : P.toSchPseudofunctor.obj V) :
    cellAt c.hom V x =
      cast (congrArg (fun a'' : StackInGroupoids.Hom P F =>
        ((p ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor).app V).toFunctor.obj x ⟶
          ((a'' ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor).app V).toFunctor.obj x) ha).symm
        (cellAt c'.hom V x) := by
  subst ha
  exact congrArg (fun k => cellAt k.hom V x) (eq_of_heq h)

/-- The component of the cell of the square of a trivial quotient is the labelled cell. -/
theorem squareCellComponent_eq_labelledCellArrow (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (e : T ≅ G)
    (w : StackActionQuotientLabelledCellWitness G F T e
      (groupSchemeActionProjectionPseudofunctor (T).X (OnBase F))
      (trivialDmStackGroupAction T F).smul rfl rfl) :
    let P := (groupSchemeActionProduct (T).X (OnBase F)).X
    let A := trivialCoherentAction (yonedaGrp.obj G) F.val
    let t : StackInGroupoids.Hom (OnBase F).X (stackActionQuotient G F A).X :=
      (stackActionQuotientAtlasMap G F A).left
    let pr : StackInGroupoids.Hom P (OnBase F).X :=
      groupSchemeActionProjectionPseudofunctor (T).X (OnBase F)
    ∀ (cell : (pr ≫ t : P.toSchPseudofunctor ⟶
        (stackActionQuotient G F A).X.toSchPseudofunctor) ≅ pr ≫ t) (_ : HEq cell w.cell)
      (V : Scheme.{0}) (b : (OnBase F).X.toSchPseudofunctor.obj ⟨op V⟩)
      (a) (i : ((schemeOverStack (T).X).toBase.app ⟨op V⟩).toFunctor.obj a ≅
        ((OnBase F).toBase.app ⟨op V⟩).toFunctor.obj b),
      squareCellComponent (W := P) (F := (OnBase F).X) (Z := (OnBase F).X)
          (X := (stackActionQuotient G F A).X) pr t pr t cell ⟨V, ⟨a, b, i⟩⟩ =
        (Pseudofunctor.CoGrothendieck.ι _ V).map (labelledCellArrow F T e w V b a i) := by
  intro P A t pr cell hcell V b a i
  let x : P.toSchPseudofunctor.obj ⟨op V⟩ := ⟨a, b, i⟩
  refine (squareCellComponent_eq_fibre t pr pr cell ⟨V, x⟩).trans ?_
  refine congrArg (Pseudofunctor.CoGrothendieck.ι _ V).map ?_
  refine (cellAt_eq_cast_of_heq (trivialDmStackGroupAction_smul_eq_proj T F).symm
    cell w.cell hcell ⟨op V⟩ x).trans ?_
  exact eq_of_heq ((cast_heq _ _).trans (heq_of_eq (cellAt_eq_isoAppComponent w.cell ⟨op V⟩ x)))

/-- If the component of a cell acts by a scalar, multiplication by its inverse undoes
the induced map on the twice pulled back module. -/
theorem stackModuleCellMap_scalar {P F Q : StackInGroupoids.{0}}
    (pr : StackInGroupoids.Hom P F) (t : StackInGroupoids.Hom F Q)
    (cell : (pr ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ pr ≫ t)
    (K : StackFiniteLocallyFreeModule Q) (x : P.toSchPseudofunctor.CoGrothendieck)
    (r r' : Γ(x.base, ⊤)) (hrr : r' * r = 1)
    (h : ∀ n, K.carrier.val.map
      (squareCellComponent (W := P) (F := F) (Z := F) (X := Q) pr t pr t cell x).op n =
      gammaSmul' K r n)
    (m : (stackFiniteLocallyFree_pullback pr (stackFiniteLocallyFree_pullback t K)).carrier.val.obj
      (op x)) :
    gammaSmul' (stackFiniteLocallyFree_pullback pr (stackFiniteLocallyFree_pullback t K)) r'
      ((stackModuleCellMap (W := P) (F := F) (Z := F) (X := Q)
        pr t pr t cell K).val.app (op x) m) = m := by
  have hc := ((isStackModuleCellMap_iff _ _ _ _ _ _ _).mp
    (isStackModuleCellMap_stackModuleCellMap pr t pr t cell K) x m).trans (h _)
  let z := (Pseudofunctor.CoGrothendieck.map t).obj ((Pseudofunctor.CoGrothendieck.map pr).obj x)
  let n : K.carrier.val.obj (op z) := m
  refine (congrArg (gammaSmul' (stackFiniteLocallyFree_pullback pr
    (stackFiniteLocallyFree_pullback t K)) r') hc).trans ?_
  refine (gammaSmul'_pullback pr (stackFiniteLocallyFree_pullback t K) x r'
    (gammaSmul' K r n)).trans ?_
  refine (gammaSmul'_pullback t K ((Pseudofunctor.CoGrothendieck.map pr).obj x) r' (gammaSmul' K r n)).trans ?_
  rw [gammaSmul'_mul, hrr, gammaSmul'_one]

/-- A cell acting trivially on the first factor and by a scalar on the second acts
on their exterior product by the same scalar. -/
theorem stackModuleCellMap_external_scalar {P F Q C : StackInGroupoids.{0}}
    (pr : StackInGroupoids.Hom P F) (t : StackInGroupoids.Hom F Q)
    (cell : (pr ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ pr ≫ t)
    (p : StackInGroupoids.Hom Q F) (q : StackInGroupoids.Hom Q C)
    (E : StackFiniteLocallyFreeModule F) (L : StackFiniteLocallyFreeModule C)
    (x : P.toSchPseudofunctor.CoGrothendieck) (r r' : Γ(x.base, ⊤)) (hrr : r' * r = 1) :
    let K := stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p E)
      (stackFiniteLocallyFree_pullback q L)
    ∀ (V : Scheme.{0}) (b : Q.toSchPseudofunctor.obj ⟨op V⟩) (m₀ : b ⟶ b),
      let z := (Pseudofunctor.CoGrothendieck.ι Q.toSchPseudofunctor V).obj b
      let a := (Pseudofunctor.CoGrothendieck.ι Q.toSchPseudofunctor V).map m₀
      let y : Q.toSchPseudofunctor.CoGrothendieck := ⟨V, b⟩
      let mm : y ⟶ y := (Pseudofunctor.CoGrothendieck.ι Q.toSchPseudofunctor V).map m₀
      ∀
      (_ : (Pseudofunctor.CoGrothendieck.map t).obj ((Pseudofunctor.CoGrothendieck.map pr).obj x) = z)
      (_ : HEq (squareCellComponent (W := P) (F := F) (Z := F) (X := Q)
        pr t pr t cell x) a) (ha : a.base = 𝟙 z.base)
      (_ : (Pseudofunctor.CoGrothendieck.map p).map mm = 𝟙 _)
      (u : Γ(z.base, ⊤)) (_ : HEq u r)
      (_ : bigJFixed_scalar_action L ((Pseudofunctor.CoGrothendieck.map q).map a) ha u)
      (m : (stackFiniteLocallyFree_pullback pr (stackFiniteLocallyFree_pullback t K)).carrier.val.obj
        (op x)),
    gammaSmul' (stackFiniteLocallyFree_pullback pr (stackFiniteLocallyFree_pullback t K)) r'
      ((stackModuleCellMap (W := P) (F := F) (Z := F) (X := Q)
        pr t pr t cell K).val.app (op x) m) = m := by
  intro K V b m₀ z a y mm hz he ha hp u hu hq m
  have hxp : (Pseudofunctor.CoGrothendieck.map p).map a = 𝟙 _ := hp
  have core : ∀ (w : Q.toSchPseudofunctor.CoGrothendieck) (a : w ⟶ w)
      (_ : (Pseudofunctor.CoGrothendieck.map t).obj ((Pseudofunctor.CoGrothendieck.map pr).obj x) = w)
      (_ : HEq (squareCellComponent (W := P) (F := F) (Z := F) (X := Q) pr t pr t cell x) a)
      (ha : a.base = 𝟙 w.base) (_ : (Pseudofunctor.CoGrothendieck.map p).map a = 𝟙 _)
      (u : Γ(w.base, ⊤)) (_ : HEq u r)
      (_ : bigJFixed_scalar_action L ((Pseudofunctor.CoGrothendieck.map q).map a) ha u),
      ∀ n, K.carrier.val.map
        (squareCellComponent (W := P) (F := F) (Z := F) (X := Q) pr t pr t cell x).op n =
        gammaSmul' K r n := by
    intro w a hw he ha hp u hu hq
    subst w
    have hh := eq_of_heq hu
    subst u
    have he' := eq_of_heq he
    intro n
    rw [he']
    exact stackFiniteLocallyFree_external_scalar p q E L a ha hp r hq n
  refine stackModuleCellMap_scalar pr t cell K x r r' hrr ?_ m
  exact core z a hz he ha hxp u hu hq

/-- A cell which at a point is a vertical arrow, trivial under projection to the first factor and
acting by a unit on the second, is undone on the exterior product by the inverse unit. -/
theorem stackModuleCellMap_external_scalar_point {P F Q C : StackInGroupoids.{0}}
    (pr : StackInGroupoids.Hom P F) (t : StackInGroupoids.Hom F Q)
    (cell : (pr ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ pr ≫ t)
    (p : StackInGroupoids.Hom Q F) (q : StackInGroupoids.Hom Q C)
    (E : StackFiniteLocallyFreeModule F) (L : StackFiniteLocallyFreeModule C)
    (V : Scheme.{0}) (c : P.toSchPseudofunctor.obj ⟨op V⟩)
    (b : F.toSchPseudofunctor.obj ⟨op V⟩) (hc : (pr.app ⟨op V⟩).toFunctor.obj c = b)
    (m₀ : (t.app ⟨op V⟩).toFunctor.obj b ⟶ (t.app ⟨op V⟩).toFunctor.obj b)
    (hh : HEq (squareCellComponent (W := P) (F := F) (Z := F) (X := Q) pr t pr t cell ⟨V, c⟩)
      ((Pseudofunctor.CoGrothendieck.ι Q.toSchPseudofunctor V).map m₀))
    -- `hb` and `hp` are spelled as the callers have them: converting them there is very slow.
    (hb : ((Pseudofunctor.CoGrothendieck.map q).map
      ((Pseudofunctor.CoGrothendieck.ι Q.toSchPseudofunctor V).map m₀)).base = 𝟙 _)
    (hp : let y : Q.toSchPseudofunctor.CoGrothendieck := ⟨V, (t.app ⟨op V⟩).toFunctor.obj b⟩
      let mm : y ⟶ y := (Pseudofunctor.CoGrothendieck.ι _ V).map m₀
      (Pseudofunctor.CoGrothendieck.map p).map mm = 𝟙 _)
    (u u' : Γ(V, ⊤)) (hu : u' * u = 1)
    (hq : bigJFixed_scalar_action L ((Pseudofunctor.CoGrothendieck.map q).map
      ((Pseudofunctor.CoGrothendieck.ι Q.toSchPseudofunctor V).map m₀)) hb u)
    (m : (stackFiniteLocallyFree_pullback pr (stackFiniteLocallyFree_pullback t
      (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p E)
        (stackFiniteLocallyFree_pullback q L)))).carrier.val.obj
        (op (⟨V, c⟩ : P.toSchPseudofunctor.CoGrothendieck))) :
    gammaSmul' (stackFiniteLocallyFree_pullback pr (stackFiniteLocallyFree_pullback t
      (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p E)
        (stackFiniteLocallyFree_pullback q L)))) u'
      ((stackModuleCellMap (W := P) (F := F) (Z := F) (X := Q) pr t pr t cell
        (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p E)
          (stackFiniteLocallyFree_pullback q L))).val.app
        (op (⟨V, c⟩ : P.toSchPseudofunctor.CoGrothendieck)) m) = m := by
  subst hc
  exact stackModuleCellMap_external_scalar pr t cell p q E L ⟨V, c⟩ u u' hu V _ m₀ rfl
    hh hb hp u HEq.rfl hq m

/-- A vertical automorphism killed by a map of stacks over the base is killed by the same map read
as a map of the underlying stacks. Kept general: matching the two readings at a particular quotient
stack is too slow for the kernel. -/
theorem vertical_map_id_of_projection {S₀ : Scheme.{0}} {Q F : StackOver S₀}
    (p : StackOver.Hom Q F) (V : Scheme.{0}) (b : Q.X.toSchPseudofunctor.obj ⟨op V⟩) (m : b ⟶ b)
    (h : let y : Q.X.toSchPseudofunctor.CoGrothendieck := ⟨V, b⟩
      let mm : y ⟶ y := (Pseudofunctor.CoGrothendieck.ι _ V).map m
      (Pseudofunctor.CoGrothendieck.map p.left).map mm = 𝟙 _) :
    let p' : StackInGroupoids.Hom Q.X F.X := p.left
    let y : Q.X.toSchPseudofunctor.CoGrothendieck := ⟨V, b⟩
    let mm : y ⟶ y := (Pseudofunctor.CoGrothendieck.ι _ V).map m
    (Pseudofunctor.CoGrothendieck.map p').map mm = 𝟙 _ :=
  h

/-- The labelled arrow is the component of the witness cell. -/
theorem labelledCellArrow_eq (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (T₀ : Grp (Over (Spec (CommRingCat.of k))))
    (e : T₀ ≅ TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1)))
    (w : StackActionQuotientLabelledCellWitness
      (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))) F T₀ e
      (groupSchemeActionProjectionPseudofunctor T₀.X (OnBase F))
      (trivialDmStackGroupAction T₀ F).smul rfl rfl)
    (V : Scheme.{0}) (b : (OnBase F).X.toSchPseudofunctor.obj ⟨op V⟩)
    (a) (i : ((schemeOverStack T₀.X).toBase.app ⟨op V⟩).toFunctor.obj a ≅
      ((OnBase F).toBase.app ⟨op V⟩).toFunctor.obj b) :
    labelledCellArrow F T₀ e w V b a i =
      (Pseudofunctor.StrongTrans.isoApp w.cell ⟨op V⟩).hom.toNatTrans.app ⟨a, b, i⟩ := rfl

attribute [local instance high] instIsNoetherianRingOfIsArtinianRing FiniteDimensional.finiteDimensional_self
/-- The cell of the quotient of a trivial torus action acts on the pullback of a bundle on the
stack, twisted by the line of a character, by the monomial of the character: multiplication by the
monomial of the opposite character undoes it. -/

theorem twistedBundle_cell_scalar (F : FppfSliceStack (Spec (CommRingCat.of k))) (e : T ≅ G)
    (w : StackActionQuotientLabelledCellWitness G F T e
      (groupSchemeActionProjectionPseudofunctor (T).X (OnBase F))
      (trivialDmStackGroupAction T F).smul rfl rfl)
    (desc : (stackActionQuotientSlicePresentation G F
      ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup (yonedaGrp.map (𝟙 G)))).1 ⟶
        F.val)
    (hd : IsTorsorQuotientCoconeEvaluation (𝟙 G) F F
      (trivialCoherentAction (yonedaGrp.obj G) F.val) (𝟙 _) desc)
    (E : StackFiniteLocallyFreeModule (OnBase F).X) (χ : ULift.{0} (Fin 1) →₀ ℤ)
    (χ' : Fin 1 → ℤ) (hχ : (fun i : Fin 1 => χ ⟨i⟩) = χ') :
    let P := (groupSchemeActionProduct (T).X (OnBase F)).X
    let A := trivialCoherentAction (yonedaGrp.obj G) F.val
    let Q := (stackActionQuotient G F A).X
    let t : StackInGroupoids.Hom (OnBase F).X Q := (stackActionQuotientAtlasMap G F A).left
    let pr : StackInGroupoids.Hom P (OnBase F).X :=
      groupSchemeActionProjectionPseudofunctor (T).X (OnBase F)
    let p : StackInGroupoids.Hom Q (OnBase F).X :=
      (trivialActionQuotientProjection G F desc hd).left
    let q : StackInGroupoids.Hom Q (quotientStackOver (G).X (Over.mk (𝟙 S))).X :=
      (stackActionQuotientForget G F A).left
    let K := stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p E)
      (stackFiniteLocallyFree_pullback q (torusCharacterLine e.symm χ))
    ∀ (cell : (pr ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ pr ≫ t)
      (_ : HEq cell w.cell) (x : P.toSchPseudofunctor.CoGrothendieck)
      (m : (stackFiniteLocallyFree_pullback pr
        (stackFiniteLocallyFree_pullback t K)).carrier.val.obj (op x)),
      gammaSmul' (stackFiniteLocallyFree_pullback pr (stackFiniteLocallyFree_pullback t K))
        (Scheme.Γ.map (show x.base ⟶ _ from x.fiber.fst.down.as).op (splitTorusMonomial S χ'))
        ((stackModuleCellMap (W := P) (F := (OnBase F).X) (Z := (OnBase F).X) (X := Q)
          pr t pr t cell K).val.app (op x) m) = m := by
  dsimp only
  intro cell hcell x m
  obtain ⟨V, ⟨a, b, i⟩⟩ := x
  refine (charUnit_labelledCell F e χ V b a i).elim fun v h => h.elim fun hv hr => ?_
  refine (stackActionQuotientForget_labelledCell_scalar F T e w e.symm χ V b a i v hv).elim fun hb hq => ?_
  have hp := trivialActionQuotientProjection_labelledCell G F T e w desc hd V b a i
    (labelledCellArrow F T e w V b a i) (labelledCellArrow_eq F T e w V b a i)
  let g : b.1.base ⟶ (G).X := ((yonedaGrp.map e.hom).app (op b.1.base)).hom
    (sliceExtensionActionGroupPoint F.property.1 F.property.2 V ⟨a, b, i⟩)
  -- The labelled cell acts at the inverse group point.
  let r : Γ(V, ⊤) := (charUnit e.symm χ (eqToHom hv ≫ g⁻¹)).val
  let r' : Γ(V, ⊤) := Scheme.Γ.map (show V ⟶ (T).X.left from a.down.as).op
    (splitTorusMonomial S χ')
  have hrr : r' * r = 1 := by
    have h₁ : r' = (charUnit e.symm χ (eqToHom hv ≫ g)).val := by
      subst hχ
      exact hr.symm
    rw [h₁]
    dsimp only [r]
    rw [← Units.val_mul, ← charUnit_mul, ← MonObj.comp_mul, mul_inv_cancel, MonObj.comp_one,
      charUnit_one, Units.val_one]
  have hh := squareCellComponent_eq_labelledCellArrow F e w cell hcell V b a i
  -- Every stack and map is written as in the statement: leaving them to unification is very slow.
  have f0 := stackModuleCellMap_external_scalar_point
    (P := (groupSchemeActionProduct (T).X (OnBase F)).X) (F := (OnBase F).X)
    (Q := (stackActionQuotient G F (trivialCoherentAction (yonedaGrp.obj G) F.val)).X)
    (C := (quotientStackOver (G).X (Over.mk (𝟙 S))).X)
    (groupSchemeActionProjectionPseudofunctor (T).X (OnBase F))
    (stackActionQuotientAtlasMap G F (trivialCoherentAction (yonedaGrp.obj G) F.val)).left
    cell (trivialActionQuotientProjection G F desc hd).left
    (stackActionQuotientForget G F (trivialCoherentAction (yonedaGrp.obj G) F.val)).left
    E (torusCharacterLine e.symm χ)
  have f1 := f0 V ⟨a, b, i⟩ b
  have f2 := by with_reducible exact f1 rfl
  have f3 := by with_reducible exact f2 (labelledCellArrow F T e w V b a i)
  have f4 := by with_reducible exact f3 (heq_of_eq hh)
  have f5 := by with_reducible exact f4 hb
  have hp' := vertical_map_id_of_projection (trivialActionQuotientProjection G F desc hd) V _
    (labelledCellArrow F T e w V b a i) (by with_reducible exact hp)
  have f6 := by with_reducible exact f5 hp'
  have f7 := by with_reducible exact f6 r r' hrr
  have f8 := by with_reducible exact f7 hq
  have f9 := by with_reducible exact f8 m
  with_reducible exact f9

end HodgeAtoms
