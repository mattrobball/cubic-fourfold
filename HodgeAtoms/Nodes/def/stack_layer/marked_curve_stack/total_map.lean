module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_aux.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.family_hom_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.map_on_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map

/-! # Maps on total spaces of families of curves over different schemes

A morphism in the total category of the stack of marked curves is a morphism `T ⟶ T'` of schemes
with an isomorphism from a family over `T` to the restriction of a family over `T'`. It induces a
map of total spaces. The morphism is determined by its two maps, of schemes and of total spaces. -/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {x y z : (markedCurveStack.{0} n).CoGrothendieck}

/-- The map of total spaces of a morphism of families of marked curves over different schemes. -/
noncomputable def markedCurveTotalMap (f : x ⟶ y) :
    (MarkedCurveSections.familyOf (T := x.base) x.fiber).space.left.obj ⟶
      (MarkedCurveSections.familyOf (T := y.base) y.fiber).space.left.obj :=
  (MarkedCurveSections.familyHom (T := x.base) f.fiber).left.hom ≫
    pullback.fst (MarkedCurveSections.familyOf (T := y.base) y.fiber).space.hom.hom
      (yoneda.map f.base)

theorem markedCurveTotalMap_def (f : x ⟶ y) :
    markedCurveTotalMap f = (MarkedCurveSections.familyHom (T := x.base) f.fiber).left.hom ≫
      pullback.fst (MarkedCurveSections.familyOf (T := y.base) y.fiber).space.hom.hom
        (yoneda.map f.base) := by
  unfold markedCurveTotalMap
  rfl

/-- The map of total spaces of a composite is the composite of the maps of total spaces. -/
theorem markedCurveTotalMap_comp (f : x ⟶ y) (g : y ⟶ z) :
    markedCurveTotalMap (f ≫ g) = markedCurveTotalMap f ≫ markedCurveTotalMap g := by
  let c := (markedCurveStack.{0} n).mapComp g.base.op.toLoc f.base.op.toLoc
  let X := MarkedCurveSections.familyOf (T := z.base) z.fiber
  have hc : (MarkedCurveSections.familyHom (T := x.base) (c.inv.toNatTrans.app z.fiber)).left.hom ≫
      pullback.fst X.space.hom.hom (yoneda.map (f.base ≫ g.base)) =
      pullback.fst (MarkedCurveSections.familyOf (T := y.base)
        (((markedCurveStack.{0} n).map g.base.op.toLoc).toFunctor.obj z.fiber)).space.hom.hom
          (yoneda.map f.base) ≫ pullback.fst X.space.hom.hom (yoneda.map g.base) := by
    have h := familyHom_mapCompHom_fst n g.base f.base (f.base ≫ g.base) rfl rfl z.fiber
    have hm : (markedCurveStack.{0} n).mapComp' g.base.op.toLoc f.base.op.toLoc
        (f.base ≫ g.base).op.toLoc rfl = c := Pseudofunctor.mapComp'_eq_mapComp _ _ _
    rw [hm] at h
    refine (congrArg (_ ≫ ·) h.symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (familyHom_comp_left_hom _ _).symm).trans ?_
    have hi : c.inv.toNatTrans.app z.fiber ≫ c.hom.toNatTrans.app z.fiber = 𝟙 _ :=
      Cat.Hom.inv_hom_id_toNatTrans_app c z.fiber
    refine (congrArg (fun m => (MarkedCurveSections.familyHom (T := x.base) m).left.hom ≫ _)
      hi).trans ?_
    exact (congrArg (· ≫ _) (familyHom_id_left_hom_aux _)).trans (Category.id_comp _)
  have hf : (f ≫ g).fiber = f.fiber ≫
      ((markedCurveStack.{0} n).map f.base.op.toLoc).toFunctor.map g.fiber ≫
        c.inv.toNatTrans.app z.fiber := rfl
  rw [markedCurveTotalMap_def, markedCurveTotalMap_def, markedCurveTotalMap_def, hf,
    familyHom_comp_left_hom, familyHom_comp_left_hom]
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hc).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (familyHom_restrict_fst n f.base g.fiber)).trans ?_)
  exact Category.assoc _ _ _

/-- The map of total spaces of an identity is the identity. -/
theorem markedCurveTotalMap_id (x : (markedCurveStack.{0} n).CoGrothendieck) :
    markedCurveTotalMap (𝟙 x) = 𝟙 _ := by
  have hi : IsIso (markedCurveTotalMap (𝟙 x)) := by
    rw [markedCurveTotalMap_def]
    obtain ⟨φ, hφ, -, -⟩ := exists_total_iso_of_familyHom (W := x.base) (𝟙 x : x ⟶ x).fiber
    have h1 : IsIso (MarkedCurveSections.familyHom (T := x.base) (𝟙 x : x ⟶ x).fiber).left.hom :=
      hφ ▸ inferInstance
    have h2 : IsIso (yoneda.map (𝟙 x : x ⟶ x).base) := by
      change IsIso (yoneda.map (𝟙 x.base))
      infer_instance
    have h3 : IsIso (pullback.fst (MarkedCurveSections.familyOf (T := x.base) x.fiber).space.hom.hom
      (yoneda.map (𝟙 x : x ⟶ x).base)) := inferInstance
    exact IsIso.comp_isIso' h1 h3
  apply (cancel_epi (markedCurveTotalMap (𝟙 x))).mp
  rw [← markedCurveTotalMap_comp, Category.id_comp, Category.comp_id]

/-- The map of total spaces of a morphism of families over a fixed scheme is its map of total
spaces. -/
theorem markedCurveTotalMap_ι {T : Scheme.{0}} {A B : (markedCurveStack.{0} n).obj ⟨op T⟩}
    (m : A ⟶ B) :
    markedCurveTotalMap ((Pseudofunctor.CoGrothendieck.ι (markedCurveStack.{0} n) T).map m) =
      (MarkedCurveSections.familyHom (T := T) m).left.hom := by
  have h := markedCurveTotalMap_id (⟨T, B⟩ : (markedCurveStack.{0} n).CoGrothendieck)
  rw [markedCurveTotalMap_def] at h ⊢
  refine (congrArg (· ≫ _) (familyHom_comp_left_hom (T := T) m _)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg ((MarkedCurveSections.familyHom (T := T) m).left.hom ≫ ·) h).trans
    (Category.comp_id _)

/-- The map of total spaces lies over the map of schemes. -/
theorem markedCurveTotalMap_over (f : x ⟶ y) :
    markedCurveTotalMap f ≫ (MarkedCurveSections.familyOf (T := y.base) y.fiber).space.hom.hom =
      (MarkedCurveSections.familyOf (T := x.base) x.fiber).space.hom.hom ≫ yoneda.map f.base := by
  obtain ⟨φ, hφ, hb, -⟩ := exists_total_iso_of_familyHom (W := x.base) f.fiber
  rw [markedCurveTotalMap_def, ← hφ, ← hb]
  refine (Category.assoc _ _ _).trans ((congrArg (φ.hom ≫ ·) pullback.condition).trans ?_)
  exact (Category.assoc _ _ _).symm

/-- The map of total spaces preserves the markings. -/
theorem markedCurveTotalMap_marking (f : x ⟶ y) (i : Fin n) :
    ((MarkedCurveSections.familyOf (T := x.base) x.fiber).marking i).hom ≫ markedCurveTotalMap f =
      yoneda.map f.base ≫ ((MarkedCurveSections.familyOf (T := y.base) y.fiber).marking i).hom := by
  obtain ⟨φ, hφ, -, hm⟩ := exists_total_iso_of_familyHom (W := x.base) f.fiber
  rw [markedCurveTotalMap_def, ← hφ]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hm i)).trans ?_)
  exact pullback.lift_fst _ _ _

/-- A morphism of families over different schemes is determined by its map of schemes and its map
of total spaces. -/
theorem markedCurveTotalMap_ext (f g : x ⟶ y) (hb : f.base = g.base)
    (hc : markedCurveTotalMap f = markedCurveTotalMap g) : f = g := by
  rcases f with ⟨a, f⟩
  rcases g with ⟨b, g⟩
  change a = b at hb
  subst hb
  refine congrArg (fun m => Pseudofunctor.CoGrothendieck.Hom.mk a m) ?_
  obtain ⟨φ, hφ, hφb, -⟩ := exists_total_iso_of_familyHom (W := x.base) f
  obtain ⟨ψ, hψ, hψb, -⟩ := exists_total_iso_of_familyHom (W := x.base) g
  refine familyHom_injective (W := x.base) f g ?_
  rw [markedCurveTotalMap_def, markedCurveTotalMap_def] at hc
  rw [← hφ, ← hψ]
  apply pullback.hom_ext
  · rw [hφ, hψ]
    exact hc
  · exact hφb.trans hψb.symm

/-- An isomorphism of total spaces over the same scheme which preserves the markings comes from an
isomorphism of families. -/
theorem exists_iso_of_markedCurve_total_iso (h : x.base = y.base)
    (φ : (MarkedCurveSections.familyOf (T := x.base) x.fiber).space.left.obj ≅
      (MarkedCurveSections.familyOf (T := y.base) y.fiber).space.left.obj)
    (hφ : φ.hom ≫ (MarkedCurveSections.familyOf (T := y.base) y.fiber).space.hom.hom =
      (MarkedCurveSections.familyOf (T := x.base) x.fiber).space.hom.hom ≫ yoneda.map (eqToHom h))
    (hφm : ∀ i, ((MarkedCurveSections.familyOf (T := x.base) x.fiber).marking i).hom ≫ φ.hom =
      yoneda.map (eqToHom h) ≫
        ((MarkedCurveSections.familyOf (T := y.base) y.fiber).marking i).hom) :
    ∃ i : x ≅ y, i.hom.base = eqToHom h ∧ markedCurveTotalMap i.hom = φ.hom := by
  have key {T : Scheme.{0}} (A B : MarkedCurveSections.Family n T)
      (θ : (MarkedCurveSections.familyOf A).space.left.obj ≅
        (MarkedCurveSections.familyOf B).space.left.obj)
      (hθ : θ.hom ≫ (MarkedCurveSections.familyOf B).space.hom.hom =
        (MarkedCurveSections.familyOf A).space.hom.hom ≫ yoneda.map (𝟙 T))
      (hθm : ∀ i, ((MarkedCurveSections.familyOf A).marking i).hom ≫ θ.hom =
        yoneda.map (𝟙 T) ≫ ((MarkedCurveSections.familyOf B).marking i).hom) :
      ∃ m : (⟨T, A⟩ : (markedCurveStack.{0} n).CoGrothendieck) ⟶ ⟨T, B⟩,
        m.base = 𝟙 T ∧ markedCurveTotalMap m = θ.hom := by
    let B' : MarkedCurveSections.Family n T :=
      ((markedCurveStack.{0} n).map (𝟙 T : T ⟶ T).op.toLoc).toFunctor.obj B
    let r : (MarkedCurveSections.familyOf B').space.left.obj ≅
        (MarkedCurveSections.familyOf B).space.left.obj :=
      @asIso _ _ _ _ (pullback.fst (MarkedCurveSections.familyOf B).space.hom.hom
        (yoneda.map (𝟙 T))) inferInstance
    have hr : r.hom ≫ (MarkedCurveSections.familyOf B).space.hom.hom =
        (MarkedCurveSections.familyOf B').space.hom.hom ≫ yoneda.map (𝟙 T) := pullback.condition
    have hrm (i : Fin n) : ((MarkedCurveSections.familyOf B').marking i).hom ≫ r.hom =
        yoneda.map (𝟙 T) ≫ ((MarkedCurveSections.familyOf B).marking i).hom :=
      pullback.lift_fst _ _ _
    obtain ⟨m, hm⟩ := exists_familyHom_of_total_iso (A := A) (B := B') (θ ≪≫ r.symm)
      (by
        refine (cancel_mono (yoneda.map (𝟙 T))).mp ?_
        rw [Category.assoc, ← hr]
        refine Eq.trans ?_ hθ
        rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc])
      (fun i => by
        refine (cancel_mono r.hom).mp ?_
        refine Eq.trans ?_ ((hθm i).trans (hrm i).symm)
        rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
          Category.comp_id])
    refine ⟨⟨𝟙 T, m⟩, rfl, ?_⟩
    rw [markedCurveTotalMap_def]
    refine (congrArg (· ≫ r.hom) hm).trans ?_
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rcases x with ⟨T, A⟩
  rcases y with ⟨T', B⟩
  change T = T' at h
  subst h
  obtain ⟨m, hm, hmt⟩ := key A B φ hφ hφm
  obtain ⟨m', hm', hmt'⟩ := key B A φ.symm
    (by
      refine (Iso.inv_comp_eq φ).2 ?_
      rw [← Category.assoc, hφ]
      change _ = (_ ≫ yoneda.map (𝟙 T)) ≫ yoneda.map (𝟙 T)
      rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id])
    (fun i => by
      refine (Iso.comp_inv_eq φ).2 ?_
      rw [Category.assoc, hφm i]
      change _ = yoneda.map (𝟙 T) ≫ yoneda.map (𝟙 T) ≫ _
      rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp])
  refine ⟨⟨m, m', ?_, ?_⟩, hm, hmt⟩
  · refine markedCurveTotalMap_ext _ _ ?_ ?_
    · change m.base ≫ m'.base = 𝟙 T
      rw [hm, hm', Category.comp_id]
    · rw [markedCurveTotalMap_comp, markedCurveTotalMap_id, hmt, hmt']
      exact φ.hom_inv_id
  · refine markedCurveTotalMap_ext _ _ ?_ ?_
    · change m'.base ≫ m.base = 𝟙 T
      rw [hm, hm', Category.comp_id]
    · rw [markedCurveTotalMap_comp, markedCurveTotalMap_id, hmt, hmt']
      exact φ.inv_hom_id

end HodgeAtoms.Stack
