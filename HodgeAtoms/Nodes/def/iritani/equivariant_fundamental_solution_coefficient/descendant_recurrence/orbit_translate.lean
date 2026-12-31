module

public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.orbit_overlap
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.orbit_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.ratfunc_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.chart_at_point
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_closed_substack_mem_of_reduced_points
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "M" => Pseudofunctor.CoGrothendieck.map

variable {Y Q : StackInGroupoids.{0}} (k : StackInGroupoids.Hom Y Q)
    (V : ClosedSubstack Y) (C : Set (dmFiniteTypeProperStacks.points Q))
    (hV : ∀ a : StackFieldPoint Y.toSchPseudofunctor,
      V.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points Y from
          Quot.mk _ ⟨a.S,a.isSpecOfField,a.x⟩) ∈ stackPointsMap k ⁻¹' C)

include hV in
set_option backward.isDefEq.respectTransparency false in
/-- A reduced family whose image in the quotient is a restriction of a
family in a saturated closed substack already lies in that substack. -/
theorem saturated_mem_of_arrow {U W : Scheme.{0}} [IsReduced U]
    (x : V.toStack.toSchPseudofunctor.obj ⟨op W⟩)
    (y : Y.toSchPseudofunctor.obj ⟨op U⟩)
    (a : (M k).obj ⟨U,y⟩ ⟶ (M k).obj ⟨W,x.obj⟩) :
    V.objects.prop ⟨op U⟩ y := by
  apply V.mem_of_isReduced_of_points
  intro p
  let q := a.base p
  have eq : stackPointsMap k (StackPoints.ofObj (X := Y) y p) =
      stackPointsMap k (StackPoints.ofObj (X := Y) (T := W) x.obj q) := by
    have := Q.isGroupoid U
    refine (stackPointsMap_ofObj_eq k y p).trans (Eq.trans ?_
      (stackPointsMap_ofObj_eq k (T := W) x.obj q).symm)
    exact (ofObj_eq_of_iso (X := Q) (asIso a.fiber) p).trans
      (ofObj_map (X := Q) a.base ((k.app ⟨op W⟩).toFunctor.obj x.obj) p)
  have hx : stackPointsMap k (StackPoints.ofObj (X := Y) (T := W) x.obj q) ∈ C := by
    rw [StackPoints.ofObj_eq_quot_mk (X := Y) (T := W) x.obj q]
    have := V.isClosedUnderMapObj
    exact (hV ⟨Spec (W.residueField q),⟨W.residueField q,Field.toIsField _,⟨Iso.refl _⟩⟩,
      (Y.toSchPseudofunctor.map (W.fromSpecResidueField q).op.toLoc).toFunctor.obj x.obj⟩).mp
      (Pseudofunctor.ObjectProperty.IsClosedUnderMapObj.map_obj V.objects
        x.property (W.fromSpecResidueField q).op.toLoc)
  have hy : stackPointsMap k (StackPoints.ofObj (X := Y) y p) ∈ C := eq.symm ▸ hx
  rw [StackPoints.ofObj_eq_quot_mk (X := Y) y p] at hy ⊢
  let r := (Y.toSchPseudofunctor.map (U.fromSpecResidueField p).op.toLoc).toFunctor.obj y
  let h : IsSpecOfField (Spec (U.residueField p)) :=
    ⟨U.residueField p,Field.toIsField _,⟨Iso.refl _⟩⟩
  let w : V.toStack.toSchPseudofunctor.obj ⟨op (Spec (U.residueField p))⟩ :=
    ⟨r,(hV ⟨_,h,r⟩).mpr hy⟩
  exact ⟨Quot.mk _ ⟨_,h,w⟩, ClosedSubstack.pointsMap_mk V _ h w⟩
local notation "pt" K:max => Spec (CommRingCat.of K)
local notation "yt" => Y.toSchPseudofunctor.CoGrothendieck
local notation "qt" => Q.toSchPseudofunctor.CoGrothendieck

include hV in
set_option backward.isDefEq.respectTransparency false in
/-- Translate a field object in a frame domain by the rational parameter.
The translate stays in that domain because the parameter specializes to one. -/
theorem orbit_translate
    (B : Set (dmFiniteTypeProperStacks.points V.toStack))
    (hB : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.toStack) B)
    (T : ClosedSubstack V.toStack)
    (hT : ∀ a : StackFieldPoint V.toStack.toSchPseudofunctor,
      T.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points V.toStack from
          Quot.mk _ ⟨a.S,a.isSpecOfField,a.x⟩) ∉ B)
    (L : StackFiniteLocallyFreeModule Q)
    (v : ∀ y : yt, L.carrier.val.obj (op ((M k).obj y)))
    (hn : ∀ {x y : yt} (f : x ⟶ y), L.carrier.val.map ((M k).map f).op (v y) = v x)
    (K : Type) [Field K] (x : V.toStack.toSchPseudofunctor.obj ⟨op (pt K)⟩)
    (hx : (T.openComplementObjects V.toStack).prop ⟨op (pt K)⟩ x) :
    let X : yt := ⟨pt K,x.obj⟩
    (∀ (R : Type) [CommRing R] (i : K →+* R) (u : Rˣ),
      ∃ (z : Y.toSchPseudofunctor.obj ⟨op (pt R)⟩)
        (a : (M k).obj ⟨pt R,z⟩ ⟶ (M k).obj X),
        a.base = Spec.map (CommRingCat.ofHom i) ∧
        v ⟨pt R,z⟩ = specSectionScalar (Q := Q) ((M k).obj ⟨pt R,z⟩).fiber u.val •
          L.carrier.val.map a.op (v X)) →
    (∀ (z : Y.toSchPseudofunctor.obj ⟨op (pt K)⟩)
      (a : (M k).obj ⟨pt K,z⟩ ⟶ (M k).obj X),
      a.base = 𝟙 (pt K) → L.carrier.val.map a.op (v X) = v ⟨pt K,z⟩ →
        Nonempty (z ⟶ x.obj)) →
    ∃ (y : V.toStack.toSchPseudofunctor.obj ⟨op (pt (RatFunc K))⟩)
      (_ : (T.openComplementObjects V.toStack).prop ⟨op (pt (RatFunc K))⟩ y)
      (δ : (M k).obj ⟨pt (RatFunc K),y.obj⟩ ⟶ (M k).obj X),
      δ.base = Spec.map (CommRingCat.ofHom (RatFunc.C : K →+* RatFunc K)) ∧
        v ⟨pt (RatFunc K),y.obj⟩ =
          specSectionScalar (Q := Q) ((M k).obj ⟨pt (RatFunc K),y.obj⟩).fiber RatFunc.X •
            L.carrier.val.map δ.op (v X) := by
  intro X move sep
  obtain ⟨R,i,u,s,g,hs,hg,hsu,hgu,hginj⟩ := exists_ratFunc_unit_specialization K
  let _ : IsDomain R := Function.Injective.isDomain g hginj
  obtain ⟨z,a,ha,hm⟩ := move R i u
  let Z : V.toStack.toSchPseudofunctor.obj ⟨op (Spec R)⟩ :=
    ⟨z,saturated_mem_of_arrow k V C hV x z a⟩
  let pull := fun {F : Type} [Field F] (p : R →+* F) =>
    (V.toStack.toSchPseudofunctor.map (Spec.map (CommRingCat.ofHom p)).op.toLoc).toFunctor.obj Z
  have res {F : Type} [Field F] (p : R →+* F) :
      ∃ b : (M k).obj ⟨pt F,(pull p).obj⟩ ⟶ (M k).obj X,
        b.base = Spec.map (CommRingCat.ofHom (p.comp i)) ∧
        v ⟨pt F,(pull p).obj⟩ = specSectionScalar (Q := Q)
          ((M k).obj ⟨pt F,(pull p).obj⟩).fiber (p u) • L.carrier.val.map b.op (v X) := by
    let f : (⟨pt F,(pull p).obj⟩ : yt) ⟶ ⟨pt (↥R),z⟩ :=
      ⟨Spec.map (CommRingCat.ofHom p),𝟙 _⟩
    refine ⟨(M k).map f ≫ a,?_,?_⟩
    · change Spec.map (CommRingCat.ofHom p) ≫ a.base = _
      rw [ha, ← Spec.map_comp]
      rfl
    · refine (hn f).symm.trans ?_
      refine (congrArg (L.carrier.val.map ((M k).map f).op) hm).trans ?_
      refine (specSectionScalar_map L ((M k).map f) p rfl u.val _).trans ?_
      exact congrArg (fun w : L.carrier.val.obj (op ((M k).obj ⟨pt F,(pull p).obj⟩)) =>
        specSectionScalar (Q := Q) ((M k).obj ⟨pt F,(pull p).obj⟩).fiber (p u) • w)
        (specSectionScalar_map_comp L ((M k).map f) a (v X))
  obtain ⟨b,hb,ev⟩ := res s
  have hbid : b.base = 𝟙 (pt K) := by
    rw [hb,hs]
    exact Spec.map_id _
  rw [hsu,map_one,one_smul] at ev
  obtain ⟨m⟩ := sep _ b hbid ev.symm
  have hm' : (T.openComplementObjects V.toStack).prop ⟨op (pt K)⟩ (pull s) := by
    have := Y.isGroupoid (pt K)
    let e : pull s ≅ x := ObjectProperty.isoMk _ (asIso m)
    exact ((T.openComplementObjects V.toStack).prop _).prop_of_iso e.symm hx
  have ho := orbit_generic_mem B hB T hT Z (Spec.map (CommRingCat.ofHom s))
    (Spec.map (CommRingCat.ofHom g)) (isDominant_specMap_of_injective g hginj) hm'
  obtain ⟨δ,hδ,eq⟩ := res g
  rw [hg] at hδ
  rw [hgu] at eq
  exact ⟨pull g,ho,δ,hδ,eq⟩

end HodgeAtoms.Stack
