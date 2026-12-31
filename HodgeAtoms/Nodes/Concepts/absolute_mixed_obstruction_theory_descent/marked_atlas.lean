module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.square_cell
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.Concepts.stack_action_quotient_forget_torsor_marking
import HodgeAtoms.Nodes.Concepts.coherent_equivariant_map_fibre_groupoid
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.evaluation_aligned
public import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
public import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.section_evaluation_cartesian
public import HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift
import HodgeAtoms.Nodes.«def».stack_layer.total_square_transport
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.co_grothendieck_hom_is_iso_of_components
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.comm_eq_of_square_eq.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtension
  sliceExtensionTotalComparison

/-- The inverse of an isomorphism over an equality of bases lies over the reverse equality. -/
private theorem eqToHom_of_inv {E B : Type*} [Category* E] [Category* B] (p : E ⥤ B)
    {x y : E} (i : x ≅ y) (h : p.obj x = p.obj y) (hi : p.map i.hom = eqToHom h) :
    p.map i.inv = eqToHom h.symm := by
  rw [← cancel_epi (p.map i.hom), ← p.map_comp, i.hom_inv_id, p.map_id, hi, eqToHom_trans,
    eqToHom_refl]

/-- Cancel the inverse markings around the cell of a square. -/
private theorem cell_cancel {C : Type*} [Category* C] {a a' b c d e : C} (h' : a = a')
    (m : a' ⟶ b) (n : b ⟶ a') (q : c ≅ b) (hm : m ≫ n = 𝟙 a') (h : a' = a) (g : a ⟶ d)
    (r : e ≅ d) :
    (eqToHom h' ≫ m) ≫ q.inv ≫ (q.hom ≫ n ≫ eqToHom h ≫ g ≫ r.inv) ≫ r.hom = g := by
  subst h'
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc, eqToHom_refl,
    Category.id_comp]
  rw [← Category.assoc, hm, Category.id_comp]

/-- A section carried along two arrows of torsors is carried along their composite. -/
private theorem section_comp {S : Scheme.{u}} (G : Grp (Over S))
    {x y z : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck} (a : x ⟶ y) (b : y ⟶ z)
    {V : Over S} (s : V ⟶ ((torsorTotalSpace G).obj x).X) :
    (s ≫ ((torsorTotalSpace G).map a).hom) ≫ ((torsorTotalSpace G).map b).hom =
      (Iso.refl V).hom ≫ s ≫ ((torsorTotalSpace G).map (a ≫ b)).hom := by
  rw [(torsorTotalSpace G).map_comp, Category.assoc]
  exact (Category.id_comp _).symm

/-- If an equivariant map takes a point as its value at a section, over the identity of the test,
then its evaluation at the section is that point. -/
theorem value_iso_of_unitLabel {S : Scheme.{u}} {G : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {Q : Mod (Over S) G.X} {V U : Over S} (h : V = U) (t : V ⟶ Q.X)
    (f : CoherentEquivariantMaps G A Q) (x : F.obj ⟨op U⟩)
    (i : f.val.obj (unitLabel t) ≅ (actionSectionFunctor A hF).obj (op ⟨U, x⟩))
    (hi : ∃ h, i.hom.base = eqToHom h) :
    ∃ e : (⟨V, coherentEquivariantMap_at G A Q V t f⟩ : F.CoGrothendieck) ≅ ⟨U, x⟩,
      ∃ h, e.hom.base = eqToHom h := by
  subst h
  obtain ⟨_, hi⟩ := hi
  obtain ⟨e⟩ := (nonempty_fiberIso_iff_actionSectionFunctor A hF (f.val.obj (unitLabel t)) V x
    (Functor.congr_obj f.property (unitLabel t)) _).2 ⟨i, hi⟩
  exact ⟨(Pseudofunctor.CoGrothendieck.ι F V).mapIso e, rfl, rfl⟩

/-- Evaluation of an equivariant map does not change when its torsor is replaced by an equal one
and the section is carried along. -/
private theorem value_transport {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (t : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (f : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj t))
    (s : t.base ⟶ ((torsorTotalSpace G).obj t).X) (z : F.CoGrothendieck)
    (hv : ∃ e : (⟨t.base, coherentEquivariantMap_at G A ((torsorTotalSpace G).obj t) t.base s f⟩ :
      F.CoGrothendieck) ≅ z, ∃ h, e.hom.base = eqToHom h)
    (y : StackActionQuotientTotal G A) (hy : y = ⟨t, f⟩) (h : t = y.base) :
    ∃ e : (⟨t.base, coherentEquivariantMap_at G A ((torsorTotalSpace G).obj y.base) t.base
      (s ≫ ((torsorTotalSpace G).map (eqToHom h)).hom) y.fiber⟩ : F.CoGrothendieck) ≅ z,
      ∃ h, e.hom.base = eqToHom h := by
  subst hy
  have hs : s ≫ ((torsorTotalSpace G).map (eqToHom h)).hom = s := by
    rw [eqToHom_refl, (torsorTotalSpace G).map_id]
    exact Category.comp_id s
  rw [hs]
  exact hv

/-- Points of a stack with an action are the equivariant maps from trivial torsors, marked by
their values at the unit sections. The functor taking a point to its equivariant map is Cartesian
over the trivial torsor functor. -/
theorem exists_unitFunctor_marked {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    let L := trivialTorsorFunctor G
    ∃ (Φ : X.val.CoGrothendieck ⥤ StackActionQuotientTotal G A)
      (hΦ : Φ ⋙ Pseudofunctor.CoGrothendieck.forget _ =
        Pseudofunctor.CoGrothendieck.forget X.val ⋙ L),
      (∀ {z z' : X.val.CoGrothendieck} (n : Φ.obj z ⟶ Φ.obj z') (g : z.base ⟶ z'.base),
        n.base ≫ eqToHom (Functor.congr_obj hΦ z') =
          eqToHom (Functor.congr_obj hΦ z) ≫ L.map g → ∃! h : z ⟶ z', h.base = g ∧ Φ.map h = n) ∧
      (∀ (y : StackActionQuotientTotal G A) (U : Over S) (ζ : y.base ≅ L.obj U),
        ∃ (z : X.val.CoGrothendieck) (hz : z.base = U) (k : y ≅ Φ.obj z),
          k.hom.base ≫ eqToHom (Functor.congr_obj hΦ z) ≫ L.map (eqToHom hz) = ζ.hom) ∧
      ∀ z : X.val.CoGrothendieck,
        ∃ e : (⟨(L.obj z.base).base, coherentEquivariantMap_at G A
            ((torsorTotalSpace G).obj (Φ.obj z).base) (L.obj z.base).base
            ((trivialTorsorPointedFamily G).sec z.base ≫
              ((torsorTotalSpace G).map (eqToHom (Functor.congr_obj hΦ z).symm)).hom)
            (Φ.obj z).fiber⟩ : X.val.CoGrothendieck) ≅ z,
          ∃ h, e.hom.base = eqToHom h := by
  intro L
  have hF := X.property.1
  obtain ⟨N, mk, hι, -, full, ess⟩ := StrictEvaluation.exists_strictLiftData_cartesian
    (unitFunctor_sectionEvaluation A hF) (fun _ => coherentEquivariantMapFibreGroupoid G A hF _)
  refine ⟨N.functor, N.functor_forget, full, ess, fun z => ?_⟩
  let s := trivialTorsorPointedFamily G
  let f : CoherentEquivariantMaps G A
    ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj z.base)) := N.pt z
  let i : f.val.obj (unitLabel (s.sec z.base)) ≅ (actionSectionFunctor A hF).obj (op z) :=
    eqToIso (s.evaluation_ev_obj A hF z.base (N.pt z)).symm ≪≫ mk z
  have hl := hι z
  let p := Pseudofunctor.Grothendieck.forget A.action
  have hi : ∃ h, i.hom.base = eqToHom h := by
    have h := IsHomLift.fac' p (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj
      (op ((Pseudofunctor.CoGrothendieck.forget X.val).obj z)))) (mk z).hom
    rw [Category.id_comp, eqToHom_trans] at h
    have hs := (s.evaluation_ev_obj A hF z.base (N.pt z)).symm
    refine ⟨_, (p.map_comp (eqToHom hs) (mk z).hom).trans ((congrArg₂ (· ≫ ·)
      (eqToHom_map p hs) h).trans (eqToHom_trans _ _))⟩
  have hv := value_iso_of_unitLabel A hF (Functor.congr_obj (trivialTorsorFunctor_forget G) z.base)
    (s.sec z.base) f z.fiber i hi
  exact value_transport G A (L.obj z.base) f (s.sec z.base) z hv _ (N.functor_obj z) _

/-- Points over isomorphic tests that agree after restriction are isomorphic in the total
category, over the isomorphism of tests. -/
private theorem total_iso_of_restriction {C : Type*} [Category* C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {V U : C} (b : V ≅ U)
    (x : F.obj ⟨op V⟩) (y : F.obj ⟨op U⟩) (i : x ≅ (F.map ⟨b.hom.op⟩).toFunctor.obj y) :
    ∃ e : (⟨V, x⟩ : F.CoGrothendieck) ≅ ⟨U, y⟩, e.hom.base = b.hom := by
  let a : (⟨V, x⟩ : F.CoGrothendieck) ⟶ ⟨U, y⟩ := ⟨b.hom, i.hom⟩
  have : IsIso a.base := b.isIso_hom
  have : IsIso a.fiber := i.isIso_hom
  have : IsIso a := coGrothendieck_hom_isIso_of_components a
  exact ⟨asIso a, rfl⟩

/-- A comparison of equivariant maps along an equivariant map of schemes carries values at a
section to values at its image, over any isomorphism of tests. -/
theorem value_iso_of_equivariantMap {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {P Q : Mod (Over S) G.X} (m : P ⟶ Q)
    (g : CoherentEquivariantMaps G A P) (f : CoherentEquivariantMaps G A Q)
    (φ : g ⟶ (coherentEquivariantMapsPrecomp G A m).obj f)
    {V U : Over S} (b : V ≅ U) (r : V ⟶ P.X) (s : U ⟶ Q.X)
    (h : r ≫ m.hom = b.hom ≫ s) :
    ∃ e : (⟨V, coherentEquivariantMap_at G A P V r g⟩ : F.CoGrothendieck) ≅
        ⟨U, coherentEquivariantMap_at G A Q U s f⟩, e.hom.base = b.hom := by
  have h := coherentEquivariantMap_at_aligned G A m g f φ b.hom r s h (hF (op V))
  generalize coherentEquivariantMap_at G A P V r g = x at h ⊢
  generalize coherentEquivariantMap_at G A Q U s f = y at h ⊢
  exact h.elim (total_iso_of_restriction b x y)

/-- On total categories the map from the quotient to the classifying stack forgets the equivariant
map and keeps its torsor. Both sides are read on the stacks themselves. -/
theorem exists_quotientForget_marking {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    let P := stackActionQuotientSlicePresentation G X A
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let D := quotientStackOver G.X (Over.mk (𝟙 S))
    let J : D.X.toSchPseudofunctor.CoGrothendieck ⥤ H.CoGrothendieck :=
      sliceExtensionTotalComparison H
    let W : (stackActionQuotient G X A).X.toSchPseudofunctor.CoGrothendieck ⥤
      StackActionQuotientTotal G A := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    ∃ eQ : map (stackActionQuotientForget G X A).left ⋙ J ≅
        W ⋙ Pseudofunctor.CoGrothendieck.forget _,
      ∀ x, ∃ h, (totalProj H).map (eQ.hom.app x) = eqToHom h := by
  intro P H D J W
  obtain ⟨eQ, heQ⟩ := stackActionQuotientForgetTorsorMarking G X A
  exact ⟨eQ, fun x => map_eqToHom_of_isHomLift _ (Over.forget S) _ (heQ x)⟩

/-- An atlas of the quotient of a stack by an action, given by the trivial torsors, with a
2-Cartesian square over the classifying stack. At every point the torsor of the atlas has a
trivialization over the test. The cell of the square is this trivialization, and the equivariant
map takes the point itself as its value at the unit section. -/
theorem exists_markedUnitAtlas {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    let P := stackActionQuotientSlicePresentation G X A
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let q := stackActionQuotientForget G X A
    let M := StackOver.ofSlice X.val X.property.1 X.property.2
    let L := trivialTorsorFunctor G
    let D := quotientStackOver G.X (Over.mk (𝟙 S))
    let J : D.X.toSchPseudofunctor.CoGrothendieck ⥤ H.CoGrothendieck :=
      sliceExtensionTotalComparison H
    let I : M.X.toSchPseudofunctor.CoGrothendieck ⥤ X.val.CoGrothendieck :=
      sliceExtensionTotalComparison X.val
    let W : (stackActionQuotient G X A).X.toSchPseudofunctor.CoGrothendieck ⥤
      StackActionQuotientTotal G A := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    ∃ (k : M.X.toSchPseudofunctor ⟶ (stackActionQuotient G X A).X.toSchPseudofunctor)
      (t : (schemeStack S).toSchPseudofunctor ⟶ D.X.toSchPseudofunctor)
      (et : map t ⋙ J ≅ schemeStackTotalFunctor S ⋙ L)
      (eQ : map q.left ⋙ J ≅ W ⋙ Pseudofunctor.CoGrothendieck.forget _)
      (β : k ≫ q.left ≅ M.toBase ≫ t),
      IsTwoCartesianWithCell (F := (stackActionQuotient G X A).X)
        (X := D.X) (F' := M.X) (X' := schemeStack S) q.left t k M.toBase β ∧
      (∀ x, ∃ h, (totalProj H).map (et.hom.app x) = eqToHom h) ∧
      (∀ x, ∃ h, (totalProj H).map (eQ.hom.app x) = eqToHom h) ∧
      ∀ z : M.X.toSchPseudofunctor.CoGrothendieck,
        let U := (I.obj z).base
        let w := W.obj ((map k).obj z)
        ∃ (m : L.obj U ⟶ w.base)
          (g : U ⟶ (schemeStackTotalFunctor S).obj ((map M.toBase).obj z)),
          (∃ h, (totalProj H).map m = eqToHom h) ∧ (∃ h, g.left = eqToHom h) ∧
          m ≫ eQ.inv.app ((map k).obj z) ≫ 
            J.map (coGrothendieckCellComponent β z) ≫ et.hom.app ((map M.toBase).obj z) = L.map g ∧
          ∃ e : (⟨(L.obj U).base, coherentEquivariantMap_at G A
              ((torsorTotalSpace G).obj w.base) (L.obj U).base
              ((trivialTorsorPointedFamily G).sec U ≫ ((torsorTotalSpace G).map m).hom) w.fiber⟩ :
                X.val.CoGrothendieck) ≅ I.obj z,
            ∃ h, e.hom.base = eqToHom h := by
  intro P H q M L D J I W
  obtain ⟨Φ, hΦ, full, ess, value⟩ := exists_unitFunctor_marked G X A
  obtain ⟨eQ, heQ'⟩ := exists_quotientForget_marking G X A
  obtain ⟨ep, hep⟩ := exists_toBase_marking X.val X.property.1 X.property.2
  have : I.IsEquivalence := sliceExtensionTotalComparison_isEquivalence X.val
  have : W.IsEquivalence :=
    have := sliceExtensionTotalComparison_isEquivalence P.1
    Functor.isEquivalence_trans (sliceExtensionTotalComparison P.1) P.2.val.functor
  have : J.IsEquivalence := sliceExtensionTotalComparison_isEquivalence H
  obtain ⟨k, t, eK, et, sq, heK, het, cell⟩ := exists_twoCartesianSquareAt_of_models
    (P := (stackActionQuotient G X A).X.toSchPseudofunctor) (H := D.X.toSchPseudofunctor)
    (Y := (schemeStack S).toSchPseudofunctor) (F := M.X.toSchPseudofunctor)
    (fun T => (stackActionQuotient G X A).X.isGroupoid _)
    (fun T => (quotientStackOver G.X (Over.mk (𝟙 S))).X.isGroupoid _)
    (fun T => (schemeStack S).isGroupoid _)
    q.left M.toBase
    (totalProj X.val) (stackActionQuotientProjection G A ⋙ Over.forget S)
    (totalProj H) (Over.forget S)
    (K' := Φ) (Q' := Pseudofunctor.CoGrothendieck.forget _)
    (p' := Pseudofunctor.CoGrothendieck.forget X.val) (t' := L)
    ((congrArg (· ⋙ totalProj H) hΦ).trans
      (congrArg (Pseudofunctor.CoGrothendieck.forget X.val ⋙ · ⋙ Over.forget S)
        (trivialTorsorFunctor_forget G)))
    rfl
    (congrArg (· ⋙ Over.forget S) (trivialTorsorFunctor_forget G))
    I W J
    (schemeStackTotalFunctor S)
    (totalComparison_forget _)
    ((congrArg (sliceExtensionTotalComparison P.1 ⋙ · ⋙ Over.forget S) P.2.property).trans
      (totalComparison_forget _))
    (totalComparison_forget _)
    schemeStackTotalFunctor_forget
    eQ heQ' ep hep hΦ
    (fun {z z'} n g h => by
      obtain ⟨m, ⟨h₁, h₂⟩, hu⟩ := full n g h
      exact ⟨m, ⟨h₂, h₁⟩, fun m' hm' => hu m' ⟨hm'.2, hm'.1⟩⟩)
    (fun y U ζ => by
      obtain ⟨z, hz, i, hi⟩ := ess y U ζ
      refine ⟨z, i, eqToIso hz.symm, ?_⟩
      subst hz
      have h : L.map (𝟙 z.base) = 𝟙 _ := L.map_id _
      refine Eq.trans ?_ (congrArg (· ≫ _) hi)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine congrArg (i.hom.base ≫ ·) ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      have h' : L.map (𝟙 z.base) ≫ L.map (𝟙 z.base) =
          𝟙 _ := (congrArg (· ≫ L.map (𝟙 z.base)) h).trans
        ((Category.id_comp _).trans h)
      exact ((congrArg (eqToHom (Functor.congr_obj hΦ z) ≫ ·) h').trans (Category.comp_id _)).symm)
  refine ⟨k, t, et, eQ, sq.comm, ?_, het, heQ', fun z => ?_⟩
  · exact IsTwoCartesianWithCell.of_square sq.square sq.apex_eq sq.fst_heq sq.snd_heq
      (TwoCartesianSquareAt.comm_heq sq).symm
  · intro U w
    let i := eK.symm.app z
    have hb : L.obj U = (Φ.obj (I.obj z)).base := (Functor.congr_obj hΦ (I.obj z)).symm
    let m : L.obj U ⟶ w.base := eqToHom hb ≫ i.hom.base
    have hz := cell z.base z.fiber
    refine ⟨m, ep.inv.app z, ?_, ?_, ?_, ?_⟩
    · obtain ⟨h, hh⟩ := heK z
      have hi := eqToHom_of_inv (stackActionQuotientProjection G A ⋙ Over.forget S) (eK.app z) h hh
      refine ⟨_, ((totalProj H).map_comp (eqToHom hb) i.hom.base).trans ((congrArg₂ (· ≫ ·)
        (eqToHom_map (totalProj H) hb) hi).trans (eqToHom_trans _ _))⟩
    · obtain ⟨h, hh⟩ := hep z
      exact ⟨h.symm, eqToHom_of_inv (Over.forget S) (ep.app z) h hh⟩
    · have hi : i.hom.base ≫ (eK.hom.app z).base = 𝟙 _ :=
        congrArg Pseudofunctor.CoGrothendieck.Hom.base (eK.inv_hom_id_app z)
      refine (congrArg (fun y => m ≫ eQ.inv.app ((map k).obj z) ≫ y ≫
        et.hom.app ((map M.toBase).obj z))
        ((congrArg J.map (coGrothendieckCellComponent_eq sq.comm z)).trans hz)).trans ?_
      exact cell_cancel hb _ _ (eQ.app ((map k).obj z)) hi _ _ (et.app ((map M.toBase).obj z))
    · obtain ⟨e, h, he⟩ := value (I.obj z)
      obtain ⟨e', he'⟩ := value_iso_of_equivariantMap G A X.property.1
        ((torsorTotalSpace G).map i.hom.base) _ _ i.hom.fiber (Iso.refl (L.obj U).base)
        ((trivialTorsorPointedFamily G).sec U ≫ ((torsorTotalSpace G).map (eqToHom hb)).hom)
        ((trivialTorsorPointedFamily G).sec U ≫ ((torsorTotalSpace G).map m).hom)
        (section_comp G _ _ _)
      refine ⟨e'.symm ≪≫ e, h, ?_⟩
      have hb : e'.inv.base = 𝟙 _ := by
        have := congrArg Pseudofunctor.CoGrothendieck.Hom.base e'.inv_hom_id
        exact ((congrArg (e'.inv.base ≫ ·) he').trans (Category.comp_id _)).symm.trans this
      exact (congrArg₂ (· ≫ ·) hb he).trans (Category.id_comp _)

end HodgeAtoms.Stack
