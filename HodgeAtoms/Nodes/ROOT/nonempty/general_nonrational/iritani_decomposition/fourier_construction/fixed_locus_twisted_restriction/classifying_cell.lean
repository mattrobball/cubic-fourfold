module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.reindexed_domain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.postcomp_curve
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.api

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections AlgebraicTopology.Singular

/-- Two presentations of families of marked curves by schemes and an isomorphism between the
schemes determine a cell on the classifying maps, with its specified action on spaces. -/
theorem bigJFixed_classifying_cell {X : SchPseudofunctor.{0}} {n : ℕ}
    (a b : X ⟶ markedCurveStack.{0} n) (σ : Equiv.Perm (Fin n))
    (K H : CoGrothendieck X ⥤ Scheme.{0})
    (p : ∀ z : CoGrothendieck X, K.obj z ⟶ z.base) (q : ∀ z : CoGrothendieck X, H.obj z ⟶ z.base)
    (s : ∀ z : CoGrothendieck X, Fin n → (z.base ⟶ K.obj z))
    (r : ∀ z : CoGrothendieck X, Fin n → (z.base ⟶ H.obj z))
    (t : ∀ z, (familyOf ((CoGrothendieck.map a).obj z).fiber).space.left.obj ≅ yoneda.obj (K.obj z))
    (v : ∀ z, (familyOf ((CoGrothendieck.map b).obj z).fiber).space.left.obj ≅ yoneda.obj (H.obj z))
    (tb : ∀ z, (t z).hom ≫ yoneda.map (p z) =
      (familyOf ((CoGrothendieck.map a).obj z).fiber).space.hom.hom)
    (vb : ∀ z, (v z).hom ≫ yoneda.map (q z) =
      (familyOf ((CoGrothendieck.map b).obj z).fiber).space.hom.hom)
    (tm : ∀ z j, ((familyOf ((CoGrothendieck.map a).obj z).fiber).marking j).hom ≫ (t z).hom =
      yoneda.map (s z j))
    (vm : ∀ z j, ((familyOf ((CoGrothendieck.map b).obj z).fiber).marking j).hom ≫ (v z).hom =
      yoneda.map (r z j))
    (tn : ∀ {z w} (f : z ⟶ w),
      HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map a).map f) ≫ (t w).hom =
        (t z).hom ≫ yoneda.map (K.map f))
    (vn : ∀ {z w} (f : z ⟶ w),
      HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map b).map f) ≫ (v w).hom =
        (v z).hom ≫ yoneda.map (H.map f))
    (u : K ≅ H) (hb : ∀ z, u.hom.app z ≫ q z = p z)
    (hm : ∀ z j, s z j ≫ u.hom.app z = r z (σ j)) :
    ∃ e : a ≅ b ≫ markedCurveStackReindex.{0} n σ, ∀ z : CoGrothendieck X,
      (familyHom (T := z.base) ((e.hom.as.app ⟨op z.base⟩).toNatTrans.app z.fiber)).left.hom ≫
        eqToHom (congrArg (fun O => O.left.obj) (familyOf_markedCurveStackReindex_space σ
          ((b.app ⟨op z.base⟩).toFunctor.obj z.fiber))) ≫
        (v z).hom = (t z).hom ≫ yoneda.map (u.hom.app z) := by
  let R := markedCurveStackReindex.{0} n σ
  let θ := fun z => t z ≪≫ yoneda.mapIso (u.app z) ≪≫ (v z).symm
  have hθ : ∀ z, (θ z).hom ≫ (v z).hom =
      (t z).hom ≫ yoneda.map (u.hom.app z) := by
    intro z
    simp only [θ, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    rfl
  suffices goal : ∃ e : a ≅ b ≫ R, ∀ (T : Scheme.{0})
      (x : X.obj ⟨op T⟩),
      (familyHom (T := T) ((e.hom.as.app ⟨op T⟩).toNatTrans.app x)).left.hom ≫
        eqToHom (congrArg (fun O => O.left.obj) (familyOf_markedCurveStackReindex_space σ
          ((b.app ⟨op T⟩).toFunctor.obj x))) = (θ ⟨T,x⟩).hom by
    obtain ⟨e, he⟩ := goal
    exact ⟨e, fun z => (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (v z).hom) (he z.base z.fiber)).trans (hθ z))⟩
  refine bigJFixed_reindexed_domain a b σ θ ?_ ?_ ?_
  · intro z
    refine Eq.trans ?_ (tb z)
    refine Eq.trans (congrArg ((θ z).hom ≫ ·) (vb z).symm) ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ yoneda.map (q z)) (hθ z)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    exact congrArg ((t z).hom ≫ ·)
      ((yoneda.map_comp _ _).symm.trans (congrArg yoneda.map (hb z)))
  · intro z j
    refine (cancel_mono (v z).hom).mp ?_
    refine Eq.trans ?_ (vm z (σ j)).symm
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (hθ z)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine Eq.trans (congrArg (· ≫ _) (tm z j)) ?_
    exact (yoneda.map_comp _ _).symm.trans (congrArg yoneda.map (hm z j))
  · intro z w f
    rw [markedCurveTotalMap_def ((CoGrothendieck.map a).map f),
      markedCurveTotalMap_def ((CoGrothendieck.map b).map f)]
    refine comp_iso_trans_of_squares
      (tn f) ?_ (vn f)
    exact (yoneda.map_comp _ _).symm.trans
      ((congrArg yoneda.map (u.hom.naturality f).symm).trans (yoneda.map_comp _ _))

end HodgeAtoms.Stack
