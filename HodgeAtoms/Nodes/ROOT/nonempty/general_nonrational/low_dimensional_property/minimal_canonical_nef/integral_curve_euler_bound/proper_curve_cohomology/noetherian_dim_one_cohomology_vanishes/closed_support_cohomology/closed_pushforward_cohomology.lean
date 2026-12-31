module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.AB

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite

universe u

/-- For a closed subset `Y` of a topological space `T` (with the subspace topology and the
inclusion `i : Y → T`) and a sheaf `F` of abelian groups on `Y`, the sheaf cohomology of the
pushforward `i_* F` on `T` is isomorphic, in every degree `p`, to the sheaf cohomology of `F`
on `Y`. Cohomology is Mathlib's `Sheaf.H` (`Ext` from the constant sheaf `ℤ`), with the group
structure of Mathlib's `Abelian.Ext.instAddCommGroup` (supplied by `letI` because instance
search does not find it for `Sheaf.H` on these sheaves). -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.closed_support_cohomology.closed_pushforward_cohomology"]
theorem HodgeAtoms.closed_pushforward_cohomology {T : TopCat.{u}} (Y : Set T) (hY : IsClosed Y)
    (F : (TopCat.of Y).Sheaf AddCommGrpCat.{u}) (p : ℕ) :
    let i : TopCat.of Y ⟶ T := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let G : CategoryTheory.Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u} :=
      (Sheaf.pushforward AddCommGrpCat.{u} i).obj F
    let F' : CategoryTheory.Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u} := F
    letI : AddCommGroup (CategoryTheory.Sheaf.H.{u} G p) := Abelian.Ext.instAddCommGroup
    letI : AddCommGroup (CategoryTheory.Sheaf.H.{u} F' p) := Abelian.Ext.instAddCommGroup
    Nonempty (CategoryTheory.Sheaf.H.{u} G p ≃+ CategoryTheory.Sheaf.H.{u} F' p) := by
  intro i G F'
  let L := Sheaf.pullback AddCommGrpCat.{u} i
  let R := Sheaf.pushforward AddCommGrpCat.{u} i
  let adj : L ⊣ R := Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i
  let : R.Additive := ⟨by intros; rfl⟩
  let : L.Additive := adj.left_adjoint_additive
  have : R.IsRightAdjoint := adj.isRightAdjoint
  have : L.IsLeftAdjoint := adj.isLeftAdjoint
  let : PreservesFiniteLimits R := inferInstance
  let : PreservesFiniteColimits L := inferInstance
  let : Functor.IsContinuous (Opens.map i) (Opens.grothendieckTopology T)
      (Opens.grothendieckTopology Y) := by
    apply Functor.isContinuous_of_coverPreserving
    · exact compatiblePreserving_opens_map i
    · exact coverPreserving_opens_map i
  let : RepresentablyFlat (Opens.map i) := instRepresentablyFlatOpensCarrierMap i
  let : PreservesFiniteLimits L := by
    dsimp [L, Sheaf.pullback]
    apply Functor.sheafPullbackConstruction.preservesFiniteLimits
  have outside : ∀ (E : (TopCat.of Y).Sheaf AddCommGrpCat.{u}) (x : T), x ∉ Y →
      IsZero (((R ⋙ Sheaf.forget AddCommGrpCat.{u} T) ⋙
        Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj E) := by
    intro E x hx
    change IsZero (Presheaf.stalk (R.obj E).obj x)
    rw [IsZero.iff_id_eq_zero]
    apply Presheaf.stalk_hom_ext
    intro U hxU
    let V : Opens T := ⟨Yᶜ, hY.isOpen_compl⟩
    have hxV : x ∈ U ⊓ V := ⟨hxU, hx⟩
    have hbot : (Opens.map i).obj (U ⊓ V) = ⊥ := by
      ext z
      simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
      intro hz
      exact hz.2 z.2
    have ht : IsTerminal ((R.obj E).obj.obj (op (U ⊓ V))) :=
      Sheaf.isTerminalOfEqEmpty E hbot
    have hz := ht.isZero
    rw [Category.comp_id, comp_zero]
    rw [← Presheaf.germ_res (R.obj E).obj
      (homOfLE (inf_le_left : U ⊓ V ≤ U)) x hxV,
      hz.eq_of_src (Presheaf.germ _ (U ⊓ V) x hxV) 0]
    exact comp_zero
  have natural : ∀ {P Q : (TopCat.of Y).Presheaf AddCommGrpCat.{u}}
      (ψ : P ⟶ Q) (y : Y),
      (Presheaf.stalkFunctor AddCommGrpCat.{u} (i y)).map
        ((Presheaf.pushforward AddCommGrpCat.{u} i).map ψ) ≫
          Q.stalkPushforward AddCommGrpCat.{u} i y =
      P.stalkPushforward AddCommGrpCat.{u} i y ≫
        (Presheaf.stalkFunctor AddCommGrpCat.{u} y).map ψ := by
    intro P Q ψ y
    apply Presheaf.stalk_hom_ext
    intro U hU
    erw [← Category.assoc, Presheaf.stalkFunctor_map_germ, Category.assoc,
      Presheaf.stalkPushforward_germ, ← Category.assoc,
      Presheaf.stalkPushforward_germ, Presheaf.stalkFunctor_map_germ]
    rfl
  have exactR : ∀ (S : ShortComplex ((TopCat.of Y).Sheaf AddCommGrpCat.{u})),
      S.Exact → (S.map R).Exact := by
    intro S hS
    rw [Sheaf.exact_iff_stalkFunctor_map_exact]
    intro x
    by_cases hx : x ∈ Y
    · let y : Y := ⟨x, hx⟩
      let e : R ⋙ Sheaf.forget AddCommGrpCat.{u} T ⋙
          Presheaf.stalkFunctor AddCommGrpCat.{u} (i y) ≅
          Sheaf.forget AddCommGrpCat.{u} (TopCat.of Y) ⋙
          Presheaf.stalkFunctor AddCommGrpCat.{u} y :=
        NatIso.ofComponents (fun E =>
          let h : IsIso (Presheaf.stalkPushforward AddCommGrpCat.{u} i E.obj y) :=
            Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
              (C := AddCommGrpCat.{u}) (f := i) Topology.IsInducing.subtypeVal E.obj y
          @asIso _ _ _ _ (Presheaf.stalkPushforward AddCommGrpCat.{u} i E.obj y) h)
          (fun ψ => natural ψ.hom y)
      have : (Sheaf.forget AddCommGrpCat.{u} (TopCat.of Y)).PreservesZeroMorphisms :=
        inferInstanceAs ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
          AddCommGrpCat.{u}).PreservesZeroMorphisms)
      have : (Presheaf.stalkFunctor (X := TopCat.of Y) AddCommGrpCat.{u} y).PreservesZeroMorphisms :=
        ⟨fun F G => colimit.hom_ext fun U => by simp [Presheaf.stalkFunctor]; exact (Limits.comp_zero (f := _)).symm⟩
      have : (Presheaf.stalkFunctor (X := T) AddCommGrpCat.{u} (i y)).PreservesZeroMorphisms :=
        ⟨fun F G => colimit.hom_ext fun U => by simp [Presheaf.stalkFunctor]; exact (Limits.comp_zero (f := _)).symm⟩
      have : (Sheaf.forget AddCommGrpCat.{u} (TopCat.of Y) ⋙
          Presheaf.stalkFunctor AddCommGrpCat.{u} y).PreservesZeroMorphisms :=
        Functor.preservesZeroMorphisms_comp _ _
      have : (Sheaf.forget AddCommGrpCat.{u} T ⋙
          Presheaf.stalkFunctor AddCommGrpCat.{u} (i y)).PreservesZeroMorphisms :=
        Functor.preservesZeroMorphisms_comp _ _
      have : (R ⋙ Sheaf.forget AddCommGrpCat.{u} T ⋙
          Presheaf.stalkFunctor AddCommGrpCat.{u} (i y)).PreservesZeroMorphisms :=
        Functor.preservesZeroMorphisms_comp _ _
      exact ShortComplex.exact_of_iso (S.mapNatIso e).symm
        ((Sheaf.exact_iff_stalkFunctor_map_exact S).mp hS y)
    · exact ShortComplex.exact_of_isZero_X₂ _ (outside S.X₂ x hx)
  let : R.PreservesHomology := R.preservesHomology_of_map_exact exactR
  let : PreservesFiniteColimits R := R.preservesFiniteColimits_of_preservesHomology
  let ZT := (constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))
  let ZY := (constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))
  have adjC : constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u} ⋙ L ⊣
      (sheafSections (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).obj
        (op (⊤ : Opens Y)) := by
    exact (constantSheafAdj (Opens.grothendieckTopology T) AddCommGrpCat.{u}
      (isTerminalTop : IsTerminal (⊤ : Opens T))).comp adj
  let eZ : L.obj ZT ≅ ZY :=
    (adjC.leftAdjointUniq (constantSheafAdj (Opens.grothendieckTopology Y)
      AddCommGrpCat.{u} (isTerminalTop : IsTerminal (⊤ : Opens Y)))).app
        (AddCommGrpCat.of (ULift.{u} ℤ))
  let : AddCommGroup (Abelian.Ext.{u} (L.obj ZT) F p) := Abelian.Ext.instAddCommGroup
  let : AddCommGroup (Abelian.Ext.{u} ZY F p) := Abelian.Ext.instAddCommGroup
  let : AddCommGroup (Abelian.Ext.{u} ZT (R.obj F) p) := Abelian.Ext.instAddCommGroup
  let eExt : Abelian.Ext.{u} (L.obj ZT) F p ≃+ Abelian.Ext.{u} ZY F p :=
    Iso.addCommGroupIsoToAddEquiv
      (((Abelian.extFunctor (C := (TopCat.of Y).Sheaf AddCommGrpCat.{u}) p).mapIso
        eZ.symm.op).app F)
  let eAdj : Abelian.Ext.{u} (L.obj ZT) F p ≃+
      Abelian.Ext.{u} ZT (R.obj F) p := adj.extEquiv
  exact ⟨eAdj.symm.trans eExt⟩
