module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.open_closed_exact_sequence.extension_by_zero_stalks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.open_closed_exact_sequence.closed_pushforward_stalks
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Submonoid.Operations
public section
open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite
universe u
/-- For a closed subset `Y` of `T`, extension by zero from its open complement and closed
pushforward form the natural short exact sequence of abelian sheaves. The extension by zero is
the sheafification of the presheaf of sections supported on opens contained in `T \ Y`, and the
map to `G` is induced by its inclusion. The second map is the unit for restriction to `Y` and
pushforward. Their stalks are the original stalk on the corresponding open or closed locus and
zero on the other locus. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.open_closed_exact_sequence"]
theorem HodgeAtoms.open_closed_exact_sequence {T : TopCat.{u}} (Y : Set T) (hY : IsClosed Y)
    (G : T.Sheaf AddCommGrpCat.{u}) :
    let W : Opens T := ⟨Yᶜ, hY.isOpen_compl⟩
    let sub : ∀ U : Opens T, AddSubgroup (G.obj.obj (op U)) := fun U =>
      @ite _ (U ≤ W) (Classical.propDecidable _) ⊤ ⊥
    let P : T.Presheaf AddCommGrpCat.{u} :=
      { obj := fun U => AddCommGrpCat.of (sub U.unop)
        map := fun {U U'} f => AddCommGrpCat.ofHom
          (AddMonoidHom.codRestrict ((G.obj.map f).hom.comp (sub U.unop).subtype) (sub U'.unop)
            (fun x => by
              by_cases hUW : U.unop ≤ W
              · have hU'W : U'.unop ≤ W := f.unop.le.trans hUW
                simp [sub, hU'W]
              · have hx0 : (x : G.obj.obj U) = 0 := by
                  simpa [sub, hUW] using x.2
                simp [hx0]))
        map_id := fun U => by
          ext x
          simp
        map_comp := fun f g => by
          ext x
          simp }
    let J : T.Sheaf AddCommGrpCat.{u} :=
      (presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).obj P
    let ι₀ : P ⟶ G.obj :=
      { app := fun U => AddCommGrpCat.ofHom (sub U.unop).subtype
        naturality := fun U U' f => by
          ext x
          rfl }
    let ι : J ⟶ G := ⟨sheafifyLift (Opens.grothendieckTopology T) ι₀ G.property⟩
    let i : TopCat.of Y ⟶ T := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let K : T.Sheaf AddCommGrpCat.{u} :=
      (Sheaf.pushforward AddCommGrpCat.{u} i).obj
        ((Sheaf.pullback AddCommGrpCat.{u} i).obj G)
    let η := (Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i).unit.app G
    ∃ hzero : ι ≫ η = 0,
      (ShortComplex.mk ι η hzero).ShortExact ∧
      (∀ x : T, x ∈ W → IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ι.hom)) ∧
      (∀ x : T, x ∉ W → IsZero (Presheaf.stalk J.obj x)) ∧
      (∀ y : Y, IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} (i y)).map η.hom)) ∧
      (∀ x : T, x ∉ Y → IsZero (Presheaf.stalk K.obj x)) := by
  classical
  dsimp only
  let W : Opens T := ⟨Yᶜ, hY.isOpen_compl⟩
  let sub : ∀ U : Opens T, AddSubgroup (G.obj.obj (op U)) := fun U =>
    @ite _ (U ≤ W) (Classical.propDecidable _) ⊤ ⊥
  let P : T.Presheaf AddCommGrpCat.{u} :=
    { obj := fun U => AddCommGrpCat.of (sub U.unop)
      map := fun {U U'} f => AddCommGrpCat.ofHom
        (AddMonoidHom.codRestrict ((G.obj.map f).hom.comp (sub U.unop).subtype) (sub U'.unop)
          (fun x => by
            by_cases hUW : U.unop ≤ W
            · have hU'W : U'.unop ≤ W := f.unop.le.trans hUW
              simp [sub, hU'W]
            · have hx0 : (x : G.obj.obj U) = 0 := by
                simpa [sub, hUW] using x.2
              simp [hx0]))
      map_id := fun U => by
        ext x
        simp
      map_comp := fun f g => by
        ext x
        simp }
  let J : T.Sheaf AddCommGrpCat.{u} :=
    (presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).obj P
  let ι₀ : P ⟶ G.obj :=
    { app := fun U => AddCommGrpCat.ofHom (sub U.unop).subtype
      naturality := fun U U' f => by
        ext x
        rfl }
  let ι : J ⟶ G := ⟨sheafifyLift (Opens.grothendieckTopology T) ι₀ G.property⟩
  let i : TopCat.of Y ⟶ T := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let K : T.Sheaf AddCommGrpCat.{u} :=
    (Sheaf.pushforward AddCommGrpCat.{u} i).obj
      ((Sheaf.pullback AddCommGrpCat.{u} i).obj G)
  let η := (Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i).unit.app G
  change ∃ hzero : ι ≫ η = 0,
    (ShortComplex.mk ι η hzero).ShortExact ∧
    (∀ x : T, x ∈ W → IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ι.hom)) ∧
    (∀ x : T, x ∉ W → IsZero (Presheaf.stalk J.obj x)) ∧
    (∀ y : Y, IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} (i y)).map η.hom)) ∧
    (∀ x : T, x ∉ Y → IsZero (Presheaf.stalk K.obj x))
  have hExt :
      (∀ x : T, x ∈ W → IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ι.hom)) ∧
      (∀ x : T, x ∉ W → IsZero (Presheaf.stalk J.obj x)) := by
    simpa [W, sub, P, J, ι₀, ι] using HodgeAtoms.extension_by_zero_stalks W G
  have hClosed :
      (∀ y : Y, IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} (i y)).map η.hom)) ∧
      (∀ x : T, x ∉ Y → IsZero (Presheaf.stalk K.obj x)) := by
    simpa [i, K, η] using HodgeAtoms.closed_pushforward_stalks Y hY G
  have hzero : ι ≫ η = 0 := by
    apply CategoryTheory.Sheaf.hom_ext
    change ι.hom ≫ η.hom = 0
    ext U s
    apply TopCat.Presheaf.section_ext K U.unop _ _
    intro x hxU
    have hstalk :
        (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ι.hom ≫
          (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom = 0 := by
      rw [← Functor.map_comp]
      by_cases hxY : x ∈ Y
      · have hz := hExt.2 x (by simpa [W] using hxY)
        exact hz.eq_of_src _ _
      · have hz := hClosed.2 x hxY
        exact hz.eq_of_tgt _ _
    rw [← Presheaf.stalkFunctor_map_germ_apply]
    rw [Functor.map_comp, hstalk]
    change AddCommGrpCat.Hom.hom
        (0 : (Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj J.obj ⟶
          (Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj K.obj) _ =
      (ConcreteCategory.hom (K.presheaf.germ (unop U) x hxU))
        (AddCommGrpCat.Hom.hom
          (0 : J.obj.obj U ⟶ K.obj.obj U) s)
    rw [AddCommGrpCat.hom_zero, AddCommGrpCat.hom_zero]
    change (0 : (Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj J.obj ⟶
      (Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj K.obj)
        (Presheaf.germ J.obj (unop U) x hxU s) = _
    simp only [AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply, AddMonoidHom.map_zero]
    change AddCommGrpCat.Hom.hom
        (0 : (Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj J.obj ⟶
          (Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj K.obj)
        (Presheaf.germ J.obj (unop U) x hxU s) = 0
    change 0 = 0
    rfl
  refine ⟨hzero, ?_, hExt.1, hExt.2, hClosed.1, hClosed.2⟩
  let S : ShortComplex (T.Sheaf AddCommGrpCat.{u}) := ShortComplex.mk ι η hzero
  have hmono : Mono ι := by
    rw [TopCat.Presheaf.mono_iff_stalk_mono]
    intro x
    by_cases hxW : x ∈ W
    · let f := (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ι.hom
      rcases (hExt.1 x hxW).out with ⟨fInv, hfInv, hfInv'⟩
      constructor
      intro A g h hgh
      have h' := congrArg (fun k => k ≫ fInv) hgh
      simpa only [Category.assoc, hfInv, Category.comp_id] using h'
    · apply Preadditive.mono_of_cancel_zero
      intro A f hfg
      exact (hExt.2 x hxW).eq_of_tgt f 0
  have hepi : Epi η := by
    constructor
    intro Z f g hfg
    apply CategoryTheory.Sheaf.hom_ext
    ext U s
    apply TopCat.Presheaf.section_ext Z U.unop _ _
    intro x hxU
    have hstalk :
        (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom ≫
          (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom =
        (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom ≫
          (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map g.hom := by
      have hfg' := congrArg (fun q => (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map q.hom) hfg
      rw [show (η ≫ f).hom = η.hom ≫ f.hom by rfl,
        show (η ≫ g).hom = η.hom ≫ g.hom by rfl,
        Functor.map_comp, Functor.map_comp] at hfg'
      exact hfg'
    have hfgx :
        (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom =
        (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map g.hom := by
      by_cases hxY : x ∈ Y
      · rcases (hClosed.1 ⟨x, hxY⟩).out with ⟨eInv, heInv, heInv'⟩
        have heInvX : eInv ≫ (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom = 𝟙 _ := by
          simpa [i] using heInv'
        have h' := congrArg (fun k => eInv ≫ k) hstalk
        simpa only [← Category.assoc, heInvX, Category.id_comp] using h'
      · have hz := hClosed.2 x hxY
        exact hz.eq_of_src _ _
    rw [← Presheaf.stalkFunctor_map_germ_apply, ← Presheaf.stalkFunctor_map_germ_apply]
    exact congrArg (fun q => q (Presheaf.germ K.obj U.unop x hxU s)) hfgx
  have hexact : S.Exact := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).2 fun x => by
    let F := Sheaf.forget AddCommGrpCat.{u} T ⋙ Presheaf.stalkFunctor AddCommGrpCat.{u} x
    let Sx := S.map F
    by_cases hxY : x ∈ Y
    · have hz : IsZero Sx.X₁ := by
        change IsZero (Presheaf.stalk J.obj x)
        exact hExt.2 x (by simpa [W] using hxY)
      have hg : IsIso Sx.g := by
        change IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom)
        exact hClosed.1 ⟨x, hxY⟩
      exact (ShortComplex.Splitting.ofIsZeroOfIsIso Sx hz hg).exact
    · have hf : IsIso Sx.f := by
        change IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ι.hom)
        exact hExt.1 x (by simpa [W] using hxY)
      have hz : IsZero Sx.X₃ := by
        change IsZero (Presheaf.stalk K.obj x)
        exact hClosed.2 x hxY
      exact (ShortComplex.Splitting.ofIsIsoOfIsZero Sx hf hz).exact
  exact ShortComplex.ShortExact.mk' hexact hmono hepi
