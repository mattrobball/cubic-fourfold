module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.Topology.KrullDimension
public import Other.AlgebraicTopology.Sheaf.MapOfLocalStalks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.closed_support_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.open_closed_exact_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.open_closed_exact_sequence.extension_by_zero_stalks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.irreducible_extension_by_zero_subsheaf_vanishing.constant_sheaf_irreducible_flasque
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.finitely_generated_subsheaf_filtration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.closed_support_cohomology.closed_pushforward_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.irreducible_extension_by_zero_subsheaf_vanishing.dimension_zero_cohomology_vanishes
public import TauCeti.Topology.Sheaves.Cohomology.Instances
import TauCeti.CategoryTheory.Sites.ExtensionByZero.Basic
import TauCeti.Topology.Sheaves.ExtensionByZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.irreducible_extension_by_zero_subsheaf_vanishing.integer_extension_by_zero_native_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.irreducible_extension_by_zero_subsheaf_vanishing.extend_by_zero_constant_sheaf_iso

public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite

universe u

namespace HodgeAtoms

/-- Extension by zero of the constant integer sheaf on the open subset `W`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.irreducible_extension_by_zero_subsheaf_vanishing.integer_extension_by_zero"]
noncomputable def integerExtensionByZero {T : TopCat.{u}} (W : Opens T) :
    T.Sheaf AddCommGrpCat.{u} :=
  (W.extendByZero AddCommGrpCat.{u}).obj
    ((constantSheaf (Opens.grothendieckTopology W) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ)))

end HodgeAtoms

end

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite

universe u

namespace HodgeAtoms

/-- The comparison between the open-supported integer sheafification and the existing
extension-by-zero sheaf induces isomorphisms on all stalks. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.irreducible_extension_by_zero_subsheaf_vanishing.open_copy_structure.local_generator.filtration_model_comparison.sheafification_iso.comparison_stalk_isomorphisms"]
theorem integerExtensionByZero_filtration_comparison_stalk_isomorphisms
    {T : TopCat.{u}} [hT : IrreducibleSpace T] (W : Opens T)
    (sub : Opens T → Opens T → AddSubgroup (ULift.{u} ℤ))
    (hsub : sub = fun W V => @ite _ (V ≤ W) (Classical.propDecidable _) ⊤ ⊥)
    (P : T.Presheaf AddCommGrpCat.{u})
    (hP : P = {
      obj := fun V => AddCommGrpCat.of (sub W V.unop)
      map := fun {V V'} f => AddCommGrpCat.ofHom
        (AddMonoidHom.codRestrict ((sub W V.unop).subtype)
          (sub W V'.unop)
          (fun x => by
            by_cases hVW : V.unop ≤ W
            · have hV'W : V'.unop ≤ W := f.unop.le.trans hVW
              simp [hsub, hV'W]
            · have hx0 : (x : ULift.{u} ℤ) = 0 := by
                simpa [hsub, hVW] using x.2
              simp [hx0]))
      map_id := fun V => by
        ext x
        simp
      map_comp := fun f g => by
        ext x
        simp })
    (Z : T.Sheaf AddCommGrpCat.{u})
    (hZ : Z = (presheafToSheaf (Opens.grothendieckTopology T)
      AddCommGrpCat.{u}).obj P) :
    ∃ f : Z ⟶ integerExtensionByZero W,
      ∀ x : T, IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom) := by
  classical
  subst sub
  let psub : ∀ V : Opens T, AddSubgroup (ULift.{u} ℤ) := fun V =>
    @ite _ (V ≤ W) (Classical.propDecidable _) ⊤ ⊥
  let P₀ : T.Presheaf AddCommGrpCat.{u} :=
    { obj := fun V => AddCommGrpCat.of (psub V.unop)
      map := fun {V V'} f => AddCommGrpCat.ofHom
        (AddMonoidHom.codRestrict
          (psub V.unop).subtype
          (psub V'.unop)
          (fun x => by
            by_cases hVW : V.unop ≤ W
            · have hV'W : V'.unop ≤ W := f.unop.le.trans hVW
              simp [psub, hV'W]
            · have hx0 : (x : ULift.{u} ℤ) = 0 := by
                simpa only [psub, ite_eq_right hVW, AddSubgroup.mem_bot] using x.2
              simp [hx0]))
      map_id := fun V => by
        ext x
        simp
      map_comp := fun f g => by
        ext x
        simp }
  rw [hP] at hZ
  subst Z
  let J := Opens.grothendieckTopology T
  let A : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)
  let C : T.Sheaf AddCommGrpCat.{u} :=
    (constantSheaf J AddCommGrpCat.{u}).obj A
  let qsub : ∀ V : Opens T, AddSubgroup (C.obj.obj (op V)) := fun V =>
    @ite _ (V ≤ W) (Classical.propDecidable _) ⊤ ⊥
  let Q : T.Presheaf AddCommGrpCat.{u} :=
    { obj := fun V => AddCommGrpCat.of (qsub V.unop)
      map := fun {V V'} f => AddCommGrpCat.ofHom
        (AddMonoidHom.codRestrict ((C.obj.map f).hom.comp (qsub V.unop).subtype)
          (qsub V'.unop)
          (fun x => by
            by_cases hVW : V.unop ≤ W
            · have hV'W : V'.unop ≤ W := f.unop.le.trans hVW
              simp [qsub, hV'W]
            · have hx0 : (x : C.obj.obj V) = 0 := by
                simpa [qsub, hVW] using x.2
              simp [hx0]))
      map_id := fun V => by
        ext x
        simp
      map_comp := fun f g => by
        ext x
        simp }
  let ι : ∀ V : Opens T, A ⟶ C.obj.obj (op V) := fun V =>
    (constantSheafAdj J AddCommGrpCat.{u} (isTerminalTop (α := Opens T))).unit.app A ≫
      C.obj.map (homOfLE (le_top : V ≤ ⊤)).op
  obtain ⟨hκiso, hκrestr, _, _⟩ := HodgeAtoms.constant_sheaf_irreducible_flasque T A
  have hιiso (V : Opens T) (hV : (V : Set T).Nonempty) : IsIso (ι V) := by
    simpa [ι, C, J] using hκiso V hV
  have hιrestr (V V' : Opens T) (h : V' ≤ V) :
      ι V ≫ C.obj.map (homOfLE h).op = ι V' := by
    simpa [ι, C, J] using hκrestr V V' h
  let α : P₀ ⟶ Q :=
    { app := fun V => AddCommGrpCat.ofHom
        (AddMonoidHom.codRestrict
          ((ι V.unop).hom.comp (psub V.unop).subtype)
          (qsub V.unop)
          (fun x => by
            by_cases hVW : V.unop ≤ W
            · simp [qsub, hVW]
            · have hx0 : (x : ULift.{u} ℤ) = 0 := by
                simpa [psub, hVW] using x.2
              simp [hx0, qsub, hVW]))
      naturality := fun V V' f => by
        ext x
        by_cases hVW : V.unop ≤ W
        · have hV'W : V'.unop ≤ W := f.unop.le.trans hVW
          simp [P₀, Q, psub, qsub, hVW, hV'W]
          have hf : f = (homOfLE f.unop.le).op := Subsingleton.elim _ _
          rw [hf]
          exact (ConcreteCategory.congr_hom
            (hιrestr V.unop V'.unop f.unop.le) (x : ULift.{u} ℤ)).symm
        · have hx0 : (x : ULift.{u} ℤ) = 0 := by
            simpa [psub, hVW] using x.2
          have hx : x = 0 := Subtype.ext hx0
          rw [hx]
          simp [qsub]
    }
  have hαiso (V : Opens T) (hV : (V : Set T).Nonempty) : IsIso (α.app (op V)) := by
    have hVW : V ≤ W ∨ ¬ V ≤ W := Classical.em _
    rcases hVW with hVW | hVW
    · have hι := hιiso V hV
      have hιbij : Function.Bijective (ι V) :=
        (ConcreteCategory.isIso_iff_bijective _).mp hι
      rw [ConcreteCategory.isIso_iff_bijective]
      constructor
      · intro x y hxy
        apply Subtype.ext
        apply hιbij.1
        have hxyVal := congrArg (fun z : qsub V => (z : C.obj.obj (op V))) hxy
        change (ι V).hom (x : ULift.{u} ℤ) = (ι V).hom (y : ULift.{u} ℤ) at hxyVal
        exact hxyVal
      · intro y
        obtain ⟨z, hz⟩ := hιbij.2 (y : C.obj.obj (op V))
        refine ⟨⟨z, by simp [psub, hVW]⟩, ?_⟩
        apply Subtype.ext
        change (ι V).hom z = (y : C.obj.obj (op V))
        exact hz
    · have hsourceZero : Subsingleton (P₀.obj (op V) : Type _) := by
        change Subsingleton (psub V)
        refine ⟨fun x y => ?_⟩
        apply Subtype.ext
        have hx : (x : ULift.{u} ℤ) = 0 := by simpa [psub, hVW] using x.2
        have hy : (y : ULift.{u} ℤ) = 0 := by simpa [psub, hVW] using y.2
        exact hx.trans hy.symm
      have htargetZero : Subsingleton (Q.obj (op V) : Type _) := by
        change Subsingleton (qsub V)
        refine ⟨fun x y => ?_⟩
        apply Subtype.ext
        have hx : (x : C.obj.obj (op V)) = 0 := by simpa [qsub, hVW] using x.2
        have hy : (y : C.obj.obj (op V)) = 0 := by simpa [qsub, hVW] using y.2
        exact hx.trans hy.symm
      rw [ConcreteCategory.isIso_iff_bijective]
      exact ⟨fun x y _ => hsourceZero.elim x y,
        fun y => ⟨0, htargetZero.elim _ y⟩⟩
  have hlocinj : Presheaf.IsLocallyInjective J α := by
    refine ⟨?_⟩
    intro V x y hxy
    by_cases hV : ((unop V : Opens T) : Set T).Nonempty
    · have hinj : Function.Injective (α.app V) :=
        (ConcreteCategory.isIso_iff_bijective _).mp (hαiso (unop V) hV) |>.1
      have hxy' : x = y := hinj hxy
      simp [hxy']
    · rw [Opens.mem_grothendieckTopology]
      intro x hx
      exact False.elim (hV ⟨x, hx⟩)
  have hlocsurj : Presheaf.IsLocallySurjective J α := by
    refine ⟨?_⟩
    intro V y
    by_cases hV : (V : Set T).Nonempty
    · have hsurj : Function.Surjective (α.app (op V)) :=
        (ConcreteCategory.isIso_iff_bijective _).mp (hαiso V hV) |>.2
      obtain ⟨x, rfl⟩ := hsurj y
      rw [Presheaf.imageSieve_app]
      exact J.top_mem V
    · rw [Opens.mem_grothendieckTopology]
      intro x hx
      exact False.elim (hV ⟨x, hx⟩)
  have hW : J.W α := (J.W_iff_isLocallyBijective α).2 ⟨hlocinj, hlocsurj⟩
  have hF : IsIso ((presheafToSheaf J AddCommGrpCat.{u}).map α) :=
    (J.W_iff α).1 hW
  let f : (presheafToSheaf J AddCommGrpCat.{u}).obj P₀ ⟶
      (presheafToSheaf J AddCommGrpCat.{u}).obj Q :=
    (presheafToSheaf J AddCommGrpCat.{u}).map α
  have hf : IsIso f := by
    dsimp [f]
    exact hF
  let e : (presheafToSheaf J AddCommGrpCat.{u}).obj Q ≅ integerExtensionByZero W :=
    (presheafToSheaf J AddCommGrpCat.{u}).mapIso (openSupportedSubgroupPresheafIso W C.obj) ≪≫
      (extendByZero_constantSheaf_iso_sheafify W A).some.symm
  refine ⟨f ≫ e.hom, ?_⟩
  intro x
  change IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (f.hom ≫ e.hom.hom))
  rw [Functor.map_comp]
  infer_instance

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.irreducible_extension_by_zero_subsheaf_vanishing.open_copy_structure.local_generator.filtration_model_comparison.sheafification_iso"]
theorem integerExtensionByZero_filtration_model_comparison_sheafification_iso
    {T : TopCat.{u}} [IrreducibleSpace T] (W : Opens T) :
    let J := Opens.grothendieckTopology T
    let sub : Opens T → ∀ _ : Opens T, AddSubgroup (ULift.{u} ℤ) := fun W V =>
      @ite _ (V ≤ W) (Classical.propDecidable _) ⊤ ⊥
    let P : Opens T → T.Presheaf AddCommGrpCat.{u} := fun W =>
      { obj := fun V => AddCommGrpCat.of (sub W V.unop)
        map := fun {V V'} f => AddCommGrpCat.ofHom
          (AddMonoidHom.codRestrict ((sub W V.unop).subtype)
            (sub W V'.unop)
            (fun x => by
              by_cases hVW : V.unop ≤ W
              · have hV'W : V'.unop ≤ W := f.unop.le.trans hVW
                simp [sub, hV'W]
              · have hx0 : (x : ULift.{u} ℤ) = 0 := by
                  simpa [sub, hVW] using x.2
                simp [hx0]))
        map_id := fun V => by
          ext x
          simp
        map_comp := fun f g => by
          ext x
          simp }
    let Z : Opens T → T.Sheaf AddCommGrpCat.{u} := fun W =>
      (presheafToSheaf J AddCommGrpCat.{u}).obj (P W)
    Nonempty (Z W ≅ integerExtensionByZero W) := by
  classical
  intro J sub P Z
  obtain ⟨f, hf⟩ := integerExtensionByZero_filtration_comparison_stalk_isomorphisms
    W sub rfl (P W) rfl (Z W) rfl
  have hIso : IsIso f := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso f
  exact ⟨asIso f⟩

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.irreducible_extension_by_zero_subsheaf_vanishing.open_copy_structure.local_generator.filtration_model_comparison"]
theorem integerExtensionByZero_filtration_model_comparison {T : TopCat.{u}}
    [IrreducibleSpace T] (W : Opens T) :
    let J := Opens.grothendieckTopology T
    let sub : Opens T → ∀ _ : Opens T, AddSubgroup (ULift.{u} ℤ) := fun W V =>
      @ite _ (V ≤ W) (Classical.propDecidable _) ⊤ ⊥
    let P : Opens T → T.Presheaf AddCommGrpCat.{u} := fun W =>
      { obj := fun V => AddCommGrpCat.of (sub W V.unop)
        map := fun {V V'} f => AddCommGrpCat.ofHom
          (AddMonoidHom.codRestrict ((sub W V.unop).subtype)
            (sub W V'.unop)
            (fun x => by
              by_cases hVW : V.unop ≤ W
              · have hV'W : V'.unop ≤ W := f.unop.le.trans hVW
                simp [sub, hV'W]
              · have hx0 : (x : ULift.{u} ℤ) = 0 := by
                  simpa [sub, hVW] using x.2
                simp [hx0]))
        map_id := fun V => by
          ext x
          simp
        map_comp := fun f g => by
          ext x
          simp }
    let Z : Opens T → T.Sheaf AddCommGrpCat.{u} := fun W =>
      (presheafToSheaf J AddCommGrpCat.{u}).obj (P W)
    let one : ∀ W : Opens T, (Z W).obj.obj (op W) := fun W =>
      ((toSheafify J (P W)).app (op W)).hom ⟨1, by simp [sub]⟩
    ∃ e : Z W ≅ integerExtensionByZero W,
      ∀ (G : T.Sheaf AddCommGrpCat.{u}) (s : G.obj.obj (op W))
          (φ : Z W ⟶ G),
        φ.hom.app (op W) (one W) = s →
        ∀ (x : T) (hx : x ∈ W),
          ∃ a : (Presheaf.stalk (integerExtensionByZero W).obj x : AddCommGrpCat.{u}),
            (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (e.inv ≫ φ).hom a =
              Presheaf.germ G.obj W x hx s := by
  classical
  let J := Opens.grothendieckTopology T
  let sub : Opens T → ∀ _ : Opens T, AddSubgroup (ULift.{u} ℤ) := fun W V =>
    @ite _ (V ≤ W) (Classical.propDecidable _) ⊤ ⊥
  let P : Opens T → T.Presheaf AddCommGrpCat.{u} := fun W =>
    { obj := fun V => AddCommGrpCat.of (sub W V.unop)
      map := fun {V V'} f => AddCommGrpCat.ofHom
        (AddMonoidHom.codRestrict ((sub W V.unop).subtype)
          (sub W V'.unop)
          (fun x => by
            by_cases hVW : V.unop ≤ W
            · have hV'W : V'.unop ≤ W := f.unop.le.trans hVW
              simp [sub, hV'W]
            · have hx0 : (x : ULift.{u} ℤ) = 0 := by
                simpa [sub, hVW] using x.2
              simp [hx0]))
      map_id := fun V => by
        ext x
        simp
      map_comp := fun f g => by
        ext x
        simp }
  let Z : Opens T → T.Sheaf AddCommGrpCat.{u} := fun W =>
    (presheafToSheaf J AddCommGrpCat.{u}).obj (P W)
  let one : ∀ W : Opens T, (Z W).obj.obj (op W) := fun W =>
    ((toSheafify J (P W)).app (op W)).hom ⟨1, by simp [sub]⟩
  obtain ⟨e⟩ := integerExtensionByZero_filtration_model_comparison_sheafification_iso W
  refine ⟨e, ?_⟩
  intro G s φ hφ x hx
  change ∃ a : (Presheaf.stalk (integerExtensionByZero W).obj x : AddCommGrpCat.{u}),
    (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (e.inv ≫ φ).hom a =
      Presheaf.germ G.obj W x hx s
  refine ⟨((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map e.hom.hom)
      (Presheaf.germ (Z W).obj W x hx (one W)), ?_⟩
  have hmap :
      (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map e.hom.hom ≫
          (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (e.inv ≫ φ).hom =
        (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ.hom := by
    rw [← Functor.map_comp]
    have he : e.hom ≫ e.inv ≫ φ = φ := Iso.hom_inv_id_assoc e φ
    exact congrArg (fun f => (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom) he
  change ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (e.inv ≫ φ).hom).hom
      (((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map e.hom.hom).hom
        (Presheaf.germ (Z W).obj W x hx (one W))) = _
  rw [← AddMonoidHom.comp_apply]
  change ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map e.hom.hom ≫
      (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (e.inv ≫ φ).hom)
      (Presheaf.germ (Z W).obj W x hx (one W)) = _
  rw [hmap, Presheaf.stalkFunctor_map_germ_apply W x hx φ.hom (one W), hφ]

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.irreducible_extension_by_zero_subsheaf_vanishing.open_copy_structure.local_generator"]
theorem irreducible_extension_by_zero_subsheaf_local_generator
    {T : TopCat.{u}} [IrreducibleSpace T] (U : Opens T)
    (R : T.Sheaf AddCommGrpCat.{u})
    (m : R ⟶ integerExtensionByZero U) [Mono m] (hR : ¬ IsZero R) :
    ∃ V : Opens T, (V : Set T).Nonempty ∧ V ≤ U ∧
      ∃ f : integerExtensionByZero V ⟶ R, Mono f ∧
        ∀ x : T, x ∈ (V : Set T) →
          IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom) := by
  classical
  let C : T.Sheaf AddCommGrpCat.{u} :=
    (constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))
  have stalkComparison (W : Opens T) :
      ∃ ι : integerExtensionByZero W ⟶ C,
        (∀ x : T, x ∈ W → IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ι.hom)) ∧
        (∀ x : T, x ∉ W → IsZero (Presheaf.stalk (integerExtensionByZero W).obj x)) := by
    obtain ⟨h1, h2⟩ := HodgeAtoms.extension_by_zero_stalks W C
    let e := (presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).mapIso
      (openSupportedSubgroupPresheafIso W C.obj) ≪≫
      (extendByZero_constantSheaf_iso_sheafify W (AddCommGrpCat.of (ULift.{u} ℤ))).some.symm
    let S := (fun {S S' : T.Sheaf AddCommGrpCat.{u}} (_ : S ≅ S') => S) e
    obtain ⟨ι, hι⟩ : ∃ ι : S ⟶ C,
        ∀ x : T, x ∈ W → IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ι.hom) :=
      ⟨⟨_⟩, h1⟩
    refine ⟨e.inv ≫ ι, ?_, ?_⟩
    · intro x hx
      let F := Presheaf.stalkFunctor AddCommGrpCat.{u} x
      change IsIso (F.map (e.inv.hom ≫ ι.hom))
      rw [Functor.map_comp]
      exact IsIso.comp_isIso' (Functor.map_isIso F e.inv.hom) (hι x hx)
    · intro x hx
      exact (h2 x hx).of_iso ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso
        ((Sheaf.forget AddCommGrpCat.{u} T).mapIso e.symm))
  obtain ⟨ι, hιiso, hιzero⟩ := stalkComparison U
  let A : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)
  obtain ⟨hconst, hrestr, -, -⟩ := HodgeAtoms.constant_sheaf_irreducible_flasque T A
  let κ : ∀ W : Opens T, A ⟶ C.obj.obj (op W) := fun W =>
    (constantSheafAdj (Opens.grothendieckTopology T) AddCommGrpCat.{u}
        (isTerminalTop (α := Opens T))).unit.app A ≫
      C.obj.map (homOfLE (le_top : W ≤ ⊤)).op
  let u1 : A := (ULift.up 1 : ULift.{u} ℤ)
  let one : C.obj.obj (op ⊤) := κ ⊤ u1
  let e : ∀ x : T, (Presheaf.stalk C.obj x : AddCommGrpCat.{u}) := fun x =>
    Presheaf.germ C.obj ⊤ x _root_.trivial one
  let K : T.Presheaf AddCommGrpCat.{u} := TopCat.Presheaf.const T A
  let η : K ⟶ C.obj := toSheafify (Opens.grothendieckTopology T) K
  have htop :
      (constantSheafAdj (Opens.grothendieckTopology T) AddCommGrpCat.{u}
        (isTerminalTop (α := Opens T))).unit.app A = η.app (op ⊤) := by
    rw [constantSheafAdj, Adjunction.comp_unit_app]
    ext a
    simp only [constantPresheafAdj_unit_app, Category.id_comp]
    rfl
  have hκtop : κ ⊤ = η.app (op ⊤) := by
    rw [← htop]
    dsimp [κ]
    rw [show C.obj.map (𝟙 (op ⊤)) = 𝟙 (C.obj.obj (op ⊤)) by simp]
    exact Category.comp_id _
  have hκiso (W : Opens T) (hW : (W : Set T).Nonempty) : IsIso (κ W) := hconst W hW
  have hκrestr (W W' : Opens T) (h : W' ≤ W) :
      κ W ≫ C.obj.map (homOfLE h).op = κ W' := hrestr W W' h
  have hκBij (W : Opens T) (hW : (W : Set T).Nonempty) :
      Function.Bijective (κ W) :=
    (ConcreteCategory.isIso_iff_bijective _).1 (hκiso W hW)
  have hκres (W : Opens T) (b : A) :
      C.obj.map (homOfLE (le_top : W ≤ ⊤)).op (κ ⊤ b) = κ W b := by
    exact ConcreteCategory.congr_hom (hκrestr ⊤ W le_top) b
  have hu (b : A) : b = (ULift.down (b : ULift.{u} ℤ)) • u1 := by
    apply ULift.ext
    change ULift.down (b : ULift.{u} ℤ) = (ULift.down (b : ULift.{u} ℤ)) • (1 : ℤ)
    simp
  have hu0 (k : ℤ) (h : k • u1 = 0) : k = 0 := by
    have h' := congrArg (fun b : ULift.{u} ℤ => b.down) h
    change k • (1 : ℤ) = 0 at h'
    simpa using h'
  have hconstStalk (x : T) :
      (TopCat.Sheaf.constantSheafStalkIso A x).hom u1 = e x := by
    change ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        (toSheafify (Opens.grothendieckTopology T) K))
        (Presheaf.germ K ⊤ x (Set.mem_univ x) u1) = e x
    rw [Presheaf.stalkFunctor_map_germ_apply]
    change Presheaf.germ C.obj ⊤ x (by trivial) (η.app (op ⊤) u1) = e x
    change Presheaf.germ C.obj ⊤ x (by trivial) (η.app (op ⊤) u1) =
      Presheaf.germ C.obj ⊤ x _root_.trivial (κ ⊤ u1)
    rw [hκtop]
  have hgen : ∀ (x : T) (a : (Presheaf.stalk C.obj x : AddCommGrpCat.{u})),
      ∃ k : ℤ, a = k • e x := by
    intro x a
    have hbij : Function.Bijective (TopCat.Sheaf.constantSheafStalkIso A x).hom :=
      (ConcreteCategory.isIso_iff_bijective _).1 (TopCat.Sheaf.constantSheafStalkIso A x).isIso_hom
    obtain ⟨b, rfl⟩ := hbij.2 a
    refine ⟨ULift.down (b : ULift.{u} ℤ), ?_⟩
    calc
      (TopCat.Sheaf.constantSheafStalkIso A x).hom b =
          (TopCat.Sheaf.constantSheafStalkIso A x).hom
            ((ULift.down (b : ULift.{u} ℤ)) • u1) := by exact congrArg _ (hu b)
      _ = (ULift.down (b : ULift.{u} ℤ)) •
          (TopCat.Sheaf.constantSheafStalkIso A x).hom u1 := map_zsmul _ _ _
      _ = _ := by rw [hconstStalk]; rfl
  have hfree : ∀ (x : T) (k : ℤ), k • e x = 0 → k = 0 := by
    intro x k hk
    have hbij : Function.Injective (TopCat.Sheaf.constantSheafStalkIso A x).hom :=
      (ConcreteCategory.isIso_iff_bijective _).1 (TopCat.Sheaf.constantSheafStalkIso A x).isIso_hom |>.1
    have hmap : (TopCat.Sheaf.constantSheafStalkIso A x).hom (k • u1) =
        (TopCat.Sheaf.constantSheafStalkIso A x).hom 0 := by
      rw [map_zsmul, hconstStalk, map_zero]
      exact hk
    exact hu0 k (hbij hmap)
  let mx : ∀ x : T, (Presheaf.stalk R.obj x : AddCommGrpCat.{u}) →+
      (Presheaf.stalk (integerExtensionByZero U).obj x : AddCommGrpCat.{u}) :=
    fun x => ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map m.hom).hom
  let ix : ∀ x : T, (Presheaf.stalk (integerExtensionByZero U).obj x : AddCommGrpCat.{u}) →+
      (Presheaf.stalk C.obj x : AddCommGrpCat.{u}) :=
    fun x => ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ι.hom).hom
  let μ : ∀ x : T, (Presheaf.stalk R.obj x : AddCommGrpCat.{u}) →+
      (Presheaf.stalk C.obj x : AddCommGrpCat.{u}) := fun x => (ix x).comp (mx x)
  have hmx : ∀ x : T, Function.Injective (mx x) := by
    intro x
    have := TopCat.Presheaf.stalk_mono_of_mono m x
    exact (AddCommGrpCat.mono_iff_injective _).1 this
  have hμinj : ∀ x : T, x ∈ U → Function.Injective (μ x) := by
    intro x hx
    have hι : Function.Injective (ix x) :=
      ((ConcreteCategory.isIso_iff_bijective _).1 (hιiso x hx)).1
    exact hι.comp (hmx x)
  have hRout : ∀ x : T, x ∉ U →
      ∀ r : (Presheaf.stalk R.obj x : AddCommGrpCat.{u}), r = 0 := by
    intro x hx r
    have hsub := AddCommGrpCat.subsingleton_of_isZero (hιzero x hx)
    apply hmx x
    exact Subsingleton.elim _ _
  let P : ℕ → Prop := fun n =>
    0 < n ∧ ∃ x : T, x ∈ U ∧
      ∃ r : (Presheaf.stalk R.obj x : AddCommGrpCat.{u}), μ x r = (n : ℤ) • e x
  have hex : ∃ n, P n := by
    have hstalk : ∃ x : T, ∃ r : (Presheaf.stalk R.obj x : AddCommGrpCat.{u}), r ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hR
      rw [TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]
      intro x
      have : Subsingleton ((Presheaf.stalk R.obj x : AddCommGrpCat.{u})) :=
        ⟨fun a b => (hcon x a).trans (hcon x b).symm⟩
      exact AddCommGrpCat.isZero_of_subsingleton ((Presheaf.stalk R.obj x : AddCommGrpCat.{u}))
    obtain ⟨x, r, hr⟩ := hstalk
    have hxU : x ∈ U := by
      by_contra hx
      exact hr (hRout x hx r)
    obtain ⟨k, hk⟩ := hgen x (μ x r)
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hk
      exact hr (hμinj x hxU (hk.trans (map_zero (μ x)).symm))
    refine ⟨k.natAbs, Int.natAbs_pos.mpr hk0, x, hxU, ?_⟩
    rcases Int.natAbs_eq k with h | h
    · exact ⟨r, by rw [← h]; exact hk⟩
    · refine ⟨-r, ?_⟩
      rw [map_neg, hk]
      conv_lhs => rw [h]
      rw [neg_smul, neg_neg]
  let n : ℕ := Nat.find hex
  obtain ⟨hnpos, x₀, hx₀U, r₀, hr₀⟩ : P n := Nat.find_spec hex
  have hmin : ∀ n' : ℕ, P n' → n ≤ n' := fun n' h => Nat.find_min' hex h
  have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hnpos
  obtain ⟨V₀, hx₀V₀, s, rfl⟩ := Presheaf.exists_germ_eq R.obj r₀
  let t : C.obj.obj (op V₀) := ι.hom.app (op V₀) (m.hom.app (op V₀) s)
  have hμgerm : ∀ (y : T) (hy : y ∈ V₀),
      μ y (Presheaf.germ R.obj V₀ y hy s) = Presheaf.germ C.obj V₀ y hy t := by
    intro y hy
    change (Presheaf.stalkFunctor AddCommGrpCat.{u} y).map ι.hom
      ((Presheaf.stalkFunctor AddCommGrpCat.{u} y).map m.hom
        (Presheaf.germ R.obj V₀ y hy s)) = _
    rw [Presheaf.stalkFunctor_map_germ_apply, Presheaf.stalkFunctor_map_germ_apply]
  have hgermone : ∀ y : T, (n : ℤ) • e y =
      Presheaf.germ C.obj ⊤ y _root_.trivial ((n : ℤ) • one) := by
    intro y
    exact (map_zsmul (Presheaf.germ C.obj ⊤ y _root_.trivial).hom (n : ℤ) one).symm
  have hgermeq : Presheaf.germ C.obj V₀ x₀ hx₀V₀ t =
      Presheaf.germ C.obj ⊤ x₀ _root_.trivial ((n : ℤ) • one) := by
    rw [← hμgerm x₀ hx₀V₀, ← hgermone x₀]
    exact hr₀
  obtain ⟨W, hx₀W, iU, iV, hW⟩ :=
    Presheaf.germ_eq C.obj (V := ⊤) x₀ hx₀V₀ _root_.trivial t ((n : ℤ) • one) hgermeq
  let V : Opens T := W ⊓ U
  have hVV₀ : V ≤ V₀ := inf_le_left.trans iU.le
  have hkey : ∀ (y : T) (hy : y ∈ V),
      μ y (Presheaf.germ R.obj V₀ y (hVV₀ hy) s) = (n : ℤ) • e y := by
    intro y hy
    rw [hμgerm y (hVV₀ hy), hgermone y]
    rw [← Presheaf.germ_res_apply C.obj iU y hy.1 t,
      ← Presheaf.germ_res_apply C.obj iV y hy.1 ((n : ℤ) • one)]
    exact congrArg _ hW
  have hRgen : ∀ (y : T) (hy : y ∈ V) (r : (Presheaf.stalk R.obj y : AddCommGrpCat.{u})),
      ∃ j : ℤ, r = j • Presheaf.germ R.obj V₀ y (hVV₀ hy) s := by
    intro y hy r
    obtain ⟨k, hk⟩ := hgen y (μ y r)
    let g := Presheaf.germ R.obj V₀ y (hVV₀ hy) s
    have hr' : μ y (r - (k / (n : ℤ)) • g) = (k % (n : ℤ)) • e y := by
      rw [map_sub, map_zsmul, hk]
      change k • e y - (k / (n : ℤ)) • μ y (Presheaf.germ R.obj V₀ y (hVV₀ hy) s) = _
      rw [hkey y hy, smul_smul, ← sub_smul]
      congr 1
      rw [Int.emod_def]
      ring
    have hmod0 : k % (n : ℤ) = 0 := by
      by_contra hne
      have hnn : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (ne_of_gt hnZ)
      have hlt : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k hnZ
      have hpos : 0 < k % (n : ℤ) := lt_of_le_of_ne hnn (Ne.symm hne)
      have hP : P (k % (n : ℤ)).toNat := by
        refine ⟨by omega, y, hy.2, r - (k / (n : ℤ)) • g, ?_⟩
        rw [hr', Int.toNat_of_nonneg hnn]
      have := hmin _ hP
      omega
    refine ⟨k / (n : ℤ), ?_⟩
    rw [hmod0, zero_smul] at hr'
    have := hμinj y hy.2 (hr'.trans (map_zero (μ y)).symm)
    exact sub_eq_zero.mp this
  have hRfree : ∀ (y : T) (hy : y ∈ V) (j : ℤ),
      j • Presheaf.germ R.obj V₀ y (hVV₀ hy) s = 0 → j = 0 := by
    intro y hy j hj
    have h := congrArg (μ y) hj
    rw [map_zsmul, hkey y hy, map_zero, smul_smul] at h
    have := hfree y _ h
    rcases mul_eq_zero.mp this with h0 | h0
    · exact h0
    · exact absurd h0 (ne_of_gt hnZ)
  let s' : R.obj.obj (op V) := R.obj.map (homOfLE hVV₀).op s
  have hs' : ∀ (y : T) (hy : y ∈ V),
      Presheaf.germ R.obj V y hy s' = Presheaf.germ R.obj V₀ y (hVV₀ hy) s :=
    fun y hy => Presheaf.germ_res_apply R.obj (homOfLE hVV₀) y hy s
  obtain ⟨hsection, _⟩ := HodgeAtoms.finitely_generated_subsheaf_filtration R
  obtain ⟨φ, hφ, _⟩ := hsection V s'
  obtain ⟨eV, htransport⟩ := HodgeAtoms.integerExtensionByZero_filtration_model_comparison V
  let f : integerExtensionByZero V ⟶ R := eV.inv ≫ φ
  have hf : ∀ (x : T) (hx : x ∈ V),
      ∃ a : (Presheaf.stalk (integerExtensionByZero V).obj x : AddCommGrpCat.{u}),
        (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom a =
          Presheaf.germ R.obj V x hx s' := htransport R s' φ hφ
  obtain ⟨ιV, hιViso, hιVzero⟩ := stalkComparison V
  have hbij : ∀ x : T, x ∈ (V : Set T) →
      Function.Bijective ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom).hom := by
    intro y hy
    let F : (Presheaf.stalk (integerExtensionByZero V).obj y : AddCommGrpCat.{u}) →+
        (Presheaf.stalk R.obj y : AddCommGrpCat.{u}) :=
      ((Presheaf.stalkFunctor AddCommGrpCat.{u} y).map f.hom).hom
    let I : (Presheaf.stalk (integerExtensionByZero V).obj y : AddCommGrpCat.{u}) →+
        (Presheaf.stalk C.obj y : AddCommGrpCat.{u}) :=
      ((Presheaf.stalkFunctor AddCommGrpCat.{u} y).map ιV.hom).hom
    have hI : Function.Injective I :=
      ((ConcreteCategory.isIso_iff_bijective _).1 (hιViso y hy)).1
    obtain ⟨a₀, ha₀⟩ := hf y hy
    have ha₀' : F a₀ = Presheaf.germ R.obj V₀ y (hVV₀ hy) s := ha₀.trans (hs' y hy)
    change Function.Bijective F
    constructor
    · rw [injective_iff_map_eq_zero]
      intro a ha
      obtain ⟨k, hk⟩ := hgen y (I a)
      obtain ⟨k₀, hk₀⟩ := hgen y (I a₀)
      have hrel : k₀ • a = k • a₀ := by
        apply hI
        rw [map_zsmul, map_zsmul, hk, hk₀, smul_smul, smul_smul, mul_comm]
      have h2 := congrArg F hrel
      rw [map_zsmul, map_zsmul, ha, smul_zero, ha₀'] at h2
      have hk0 : k = 0 := hRfree y hy k h2.symm
      apply hI
      rw [hk, hk0, zero_smul, map_zero]
    · intro r
      obtain ⟨j, hj⟩ := hRgen y hy r
      refine ⟨j • a₀, ?_⟩
      rw [map_zsmul, ha₀', hj]
  have hiso : ∀ x : T, x ∈ (V : Set T) →
      IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom) := by
    intro y hy
    exact (ConcreteCategory.isIso_iff_bijective _).2 (hbij y hy)
  refine ⟨V, ⟨x₀, hx₀W, hx₀U⟩, inf_le_right, f, ?_, hiso⟩
  rw [TopCat.Presheaf.mono_iff_stalk_mono]
  intro x
  by_cases hx : x ∈ V
  · have := hiso x hx
    infer_instance
  · have hsub := AddCommGrpCat.subsingleton_of_isZero (hιVzero x hx)
    exact (AddCommGrpCat.mono_iff_injective _).2 (fun a b _ => @Subsingleton.elim _ hsub a b)

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.irreducible_extension_by_zero_subsheaf_vanishing.open_copy_structure"]
theorem irreducible_extension_by_zero_subsheaf_open_copy
    {T : TopCat.{u}} [IrreducibleSpace T] (U : Opens T)
    (R : T.Sheaf AddCommGrpCat.{u})
    (m : R ⟶ integerExtensionByZero U) [Mono m] :
    IsZero R ∨ ∃ V : Opens T, (V : Set T).Nonempty ∧ V ≤ U ∧
      ∃ Q : T.Sheaf AddCommGrpCat.{u},
        ∃ f : integerExtensionByZero V ⟶ R,
        ∃ g : R ⟶ Q, ∃ hfg : f ≫ g = 0,
            (ShortComplex.mk f g hfg).ShortExact ∧
              ∀ x : T, x ∈ (V : Set T) → IsZero (Presheaf.stalk Q.obj x) := by
  classical
  by_cases hR : IsZero R
  · exact Or.inl hR
  · obtain ⟨V, hV, hVU, f, hfMono, hf⟩ :=
      HodgeAtoms.irreducible_extension_by_zero_subsheaf_local_generator U R m hR
    let Q : T.Sheaf AddCommGrpCat.{u} := cokernel f
    let g : R ⟶ Q := cokernel.π f
    have hfg : f ≫ g = 0 := by
      dsimp [g]
      exact cokernel.condition f
    let S : ShortComplex (T.Sheaf AddCommGrpCat.{u}) := ShortComplex.mk f g hfg
    have hS : S.ShortExact := by
      apply ShortComplex.ShortExact.mk'
      · dsimp [S, g, Q]
        exact ShortComplex.exact_cokernel f
      · dsimp [S]
        exact hfMono
      · dsimp [S, g, Q]
        infer_instance
    refine Or.inr ⟨V, hV, hVU, Q, f, g, hfg, hS, ?_⟩
    intro x hx
    let F := Sheaf.forget AddCommGrpCat.{u} T ⋙
      Presheaf.stalkFunctor AddCommGrpCat.{u} x
    have hSx : (S.map F).ShortExact := hS.map_of_exact F
    have hfIso : IsIso ((S.map F).f) := by
      change IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom)
      exact hf x hx
    exact (hSx.isIso_f_iff).mp hfIso

end HodgeAtoms

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.irreducible_extension_by_zero_subsheaf_vanishing"]
theorem irreducible_extension_by_zero_subsheaf_vanishing
    (T : TopCat.{u}) [NoetherianSpace T] [IrreducibleSpace T]
    (hdim : topologicalKrullDim T ≤ 1)
    (U : Opens T) (R : T.Sheaf AddCommGrpCat.{u})
    (m : R ⟶ HodgeAtoms.integerExtensionByZero U) [Mono m]
    (p : ℕ) (hp : 2 ≤ p) :
    Subsingleton (CategoryTheory.Sheaf.H R p) := by
  classical
  /- On an irreducible space of topological Krull dimension at most 1, a proper closed
  subspace has no strict pair of irreducible closed subsets: the closed embedding
  transports the pair into `T`, and `univ` extends it to a chain of length 2. -/
  have proper_closed_no_strict_irreducible_pair
      {T : TopCat.{u}} [IrreducibleSpace T]
      (hdim : topologicalKrullDim T ≤ 1)
      (Y : Set T) (hY : IsClosed Y) (hYproper : Y ≠ (Set.univ : Set T)) :
      ∀ Z₀ Z₁ : Set (TopCat.of Y), IsIrreducible Z₀ → IsClosed Z₀ →
        IsIrreducible Z₁ → IsClosed Z₁ → ¬ Z₀ ⊂ Z₁ := by
    intro Z₀ Z₁ hZ₀i hZ₀c hZ₁i hZ₁c hlt
    let A : IrreducibleCloseds (TopCat.of Y) := ⟨Z₀, hZ₀i, hZ₀c⟩
    let B : IrreducibleCloseds (TopCat.of Y) := ⟨Z₁, hZ₁i, hZ₁c⟩
    have hAB : A < B := by
      rw [← SetLike.coe_ssubset_coe]
      simpa [A, B, IrreducibleCloseds.coe_mk] using hlt
    have hEmb : Topology.IsClosedEmbedding (Subtype.val : (TopCat.of Y) → T) :=
      hY.isClosedEmbedding_subtypeVal
    let hInd : Topology.IsInducing (Subtype.val : (TopCat.of Y) → T) := hEmb.isInducing
    let fA : IrreducibleCloseds T := IrreducibleCloseds.map Subtype.val hInd.continuous A
    let fB : IrreducibleCloseds T := IrreducibleCloseds.map Subtype.val hInd.continuous B
    have hfAB : fA < fB := IrreducibleCloseds.map_strictMono_of_isInducing hInd hAB
    have hBsub : (fB : Set T) ⊆ Y := by
      rw [IrreducibleCloseds.coe_map]
      calc
        closure (Subtype.val '' (B : Set (TopCat.of Y))) ⊆ closure Y :=
          closure_mono (Subtype.coe_image_subset Y _)
        _ = Y := hY.closure_eq
    have hBne : (fB : Set T) ≠ Set.univ := fun hEq =>
      hYproper <| Set.eq_univ_of_univ_subset <| by simpa [hEq] using hBsub
    let U : IrreducibleCloseds T :=
      ⟨Set.univ, IrreducibleSpace.isIrreducible_univ T, isClosed_univ⟩
    have hle : fB ≤ U := by
      rw [← SetLike.coe_subset_coe, IrreducibleCloseds.coe_mk]
      exact Set.subset_univ _
    have hnot : ¬ U ≤ fB := by
      intro hUB
      have : Set.univ ⊆ (fB : Set T) := by
        simpa [U, IrreducibleCloseds.coe_mk] using (SetLike.coe_subset_coe.mpr hUB)
      exact hBne (Set.eq_univ_of_univ_subset this)
    have hfBU : fB < U := lt_of_le_not_ge hle hnot
    have hkrull :
        ∀ x : IrreducibleCloseds T, IsMin x ∨ IsMax x :=
      (Order.krullDim_le_one_iff (α := IrreducibleCloseds T)).mp (by
        simpa [topologicalKrullDim] using hdim)
    exact (hkrull fB).elim (not_isMin_of_lt hfAB) (not_isMax_of_lt hfBU)

  rcases HodgeAtoms.irreducible_extension_by_zero_subsheaf_open_copy U R m with hRzero |
    ⟨V, hV, hVU, Q, f, g, hfg, hQR, hQV⟩
  · exact CategoryTheory.Sheaf.subsingleton_H_of_isZero hRzero p
  have hY : IsClosed ((V : Set T)ᶜ) := V.2.isClosed_compl
  have hYproper : (V : Set T)ᶜ ≠ (Set.univ : Set T) := by
    intro h
    obtain ⟨x, hx⟩ := hV
    have hxY : x ∈ (V : Set T)ᶜ := by rw [h]; simp
    exact hxY hx
  let Y : Set T := (V : Set T)ᶜ
  have hdimY := proper_closed_no_strict_irreducible_pair hdim Y
    (by simpa [Y] using hY) (by simpa [Y] using hYproper)
  let i : TopCat.of Y ⟶ T := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let C : T.Sheaf AddCommGrpCat.{u} :=
    (constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))
  let F_C : (TopCat.of Y).Sheaf AddCommGrpCat.{u} :=
    (Sheaf.pullback AddCommGrpCat.{u} i).obj C
  have hF_C : (F_C).IsFlasque ∧
      ∀ q : ℕ, 1 ≤ q → Subsingleton (CategoryTheory.Sheaf.H F_C q) := by
    let : NoetherianSpace (TopCat.of Y) := inferInstance
    exact HodgeAtoms.dimension_zero_cohomology_vanishes (TopCat.of Y) hdimY F_C
  have hp1 : 1 ≤ p := by omega
  let q : ℕ := p - 1
  have hq1 : 1 ≤ q := by dsimp [q]; omega
  have hqp : q + 1 = p := by dsimp [q]; omega
  have hF_C_p : Subsingleton (CategoryTheory.Sheaf.H F_C p) := hF_C.2 p hp1
  have hF_C_q : Subsingleton (CategoryTheory.Sheaf.H F_C q) := hF_C.2 q hq1
  let K : T.Sheaf AddCommGrpCat.{u} := (Sheaf.pushforward AddCommGrpCat.{u} i).obj F_C
  let : AddCommGroup (CategoryTheory.Sheaf.H K p) := Abelian.Ext.instAddCommGroup
  let : AddCommGroup (CategoryTheory.Sheaf.H F_C p) := Abelian.Ext.instAddCommGroup
  let : AddCommGroup (CategoryTheory.Sheaf.H K q) := Abelian.Ext.instAddCommGroup
  let : AddCommGroup (CategoryTheory.Sheaf.H F_C q) := Abelian.Ext.instAddCommGroup
  have hK_q : Subsingleton (CategoryTheory.Sheaf.H K q) := by
    obtain ⟨e⟩ := HodgeAtoms.closed_pushforward_cohomology Y hY F_C q
    refine ⟨?_⟩
    intro a b
    exact e.injective (hF_C_q.elim (e a) (e b))
  let F_Q : (TopCat.of Y).Sheaf AddCommGrpCat.{u} :=
    (Sheaf.pullback AddCommGrpCat.{u} i).obj Q
  have hQoff : ∀ x : T, x ∉ Y → IsZero (Presheaf.stalk Q.obj x) := by
    intro x hx
    apply hQV x
    simpa [Y] using hx
  let : AddCommGroup (CategoryTheory.Sheaf.H Q p) := Abelian.Ext.instAddCommGroup
  let : AddCommGroup (CategoryTheory.Sheaf.H F_Q p) := Abelian.Ext.instAddCommGroup
  have hF_Q : Subsingleton (CategoryTheory.Sheaf.H F_Q p) := by
    let : NoetherianSpace (TopCat.of Y) := inferInstance
    exact (HodgeAtoms.dimension_zero_cohomology_vanishes (TopCat.of Y) hdimY F_Q).2 p hp1
  have hQ_p : Subsingleton (CategoryTheory.Sheaf.H Q p) := by
    obtain ⟨e⟩ := HodgeAtoms.closed_support_cohomology Y hY Q hQoff p
    refine ⟨?_⟩
    intro a b
    exact e.injective (hF_Q.elim (e a) (e b))
  have hCflasque : C.IsFlasque := by
    have hc := HodgeAtoms.constant_sheaf_irreducible_flasque T
      (AddCommGrpCat.of (ULift.{u} ℤ))
    simpa [C] using hc.2.2.2
  let : C.IsFlasque := hCflasque
  have hCcoh (n : ℕ) (hn : 1 ≤ n) :
      Subsingleton (CategoryTheory.Sheaf.H C n) :=
    by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact TopCat.Sheaf.IsFlasque.subsingleton_cohomology_succ C m
  have hJ_p : Subsingleton (CategoryTheory.Sheaf.H (HodgeAtoms.integerExtensionByZero V) p) := by
    have hC_p : Subsingleton (CategoryTheory.Sheaf.H C p) := hCcoh p hp1
    obtain ⟨hzero₀, hExact₀, _, _, _, _⟩ :=
      HodgeAtoms.open_closed_exact_sequence Y hY C
    have hW : (⟨Yᶜ, hY.isOpen_compl⟩ : Opens T) = V := by
      apply Opens.ext
      simp [Y]
    let S₀ : ShortComplex (T.Sheaf AddCommGrpCat.{u}) :=
      ShortComplex.mk _ _ hzero₀
    have hExactS₀ : S₀.ShortExact := hExact₀
    let : AddCommGroup (CategoryTheory.Sheaf.H S₀.X₁ p) := Abelian.Ext.instAddCommGroup
    let : AddCommGroup (CategoryTheory.Sheaf.H S₀.X₂ p) := Abelian.Ext.instAddCommGroup
    let : AddCommGroup (CategoryTheory.Sheaf.H S₀.X₃ q) := Abelian.Ext.instAddCommGroup
    have hS₀ : Subsingleton (CategoryTheory.Sheaf.H S₀.X₁ p) := by
      refine ⟨?_⟩
      intro a b
      have hz (x : CategoryTheory.Sheaf.H S₀.X₁ p) : x = 0 := by
        have hx : CategoryTheory.Sheaf.H.map S₀.f p x = 0 := by
          have h := hC_p.elim (CategoryTheory.Sheaf.H.map S₀.f p x) 0
          simpa using h
        obtain ⟨z, hz⟩ :=
          CategoryTheory.Sheaf.H.longSequence_exact₁ hExactS₀ x hx hqp
        have hz0 : z = 0 := hK_q.elim z 0
        calc
          x = CategoryTheory.Sheaf.H.δ hExactS₀ q p hqp z := hz.symm
          _ = CategoryTheory.Sheaf.H.δ hExactS₀ q p hqp 0 := by rw [hz0]
          _ = 0 := map_zero _
      exact (hz a).trans (hz b).symm
    rw [← hW]
    let e : S₀.X₁ ≅ integerExtensionByZero ⟨Yᶜ, hY.isOpen_compl⟩ :=
      (presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).mapIso
        (openSupportedSubgroupPresheafIso _ C.obj) ≪≫
      (extendByZero_constantSheaf_iso_sheafify ⟨Yᶜ, hY.isOpen_compl⟩
        (AddCommGrpCat.of (ULift.{u} ℤ))).some.symm
    let eH := (CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology T) p).mapIso e
    exact ⟨fun a b =>
      ((ConcreteCategory.isIso_iff_bijective eH.inv).mp eH.isIso_inv).1 (hS₀.elim _ _)⟩
  let S : ShortComplex (T.Sheaf AddCommGrpCat.{u}) := ShortComplex.mk f g hfg
  let : AddCommGroup (CategoryTheory.Sheaf.H S.X₁ p) := Abelian.Ext.instAddCommGroup
  let : AddCommGroup (CategoryTheory.Sheaf.H S.X₂ p) := Abelian.Ext.instAddCommGroup
  let : AddCommGroup (CategoryTheory.Sheaf.H S.X₃ p) := Abelian.Ext.instAddCommGroup
  have hR_p : Subsingleton (CategoryTheory.Sheaf.H R p) := by
    refine ⟨?_⟩
    intro a b
    have hz (x : CategoryTheory.Sheaf.H R p) : x = 0 := by
      have hx : CategoryTheory.Sheaf.H.map S.g p x = 0 := by
        have h := hQ_p.elim (CategoryTheory.Sheaf.H.map S.g p x) 0
        simpa using h
      obtain ⟨y, hy⟩ := CategoryTheory.Sheaf.H.longSequence_exact₂ hQR x hx
      have hy0 : y = 0 := hJ_p.elim y 0
      calc
        x = CategoryTheory.Sheaf.H.map S.f p y := hy.symm
        _ = CategoryTheory.Sheaf.H.map S.f p 0 := by rw [hy0]
        _ = 0 := map_zero _
    exact (hz a).trans (hz b).symm
  exact hR_p

end HodgeAtoms
