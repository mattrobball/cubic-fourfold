module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
import StacksFrontier.CategoryTheory.Sites.JointlyLocallySurjective

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

set_option linter.style.haveILetI false in
/-- Sectionwise description of the inverse image of a ring sheaf and of a structure map out
of it. Let `g` be a geometric morphism from `K`-sheaves on `D` to `J`-sheaves on `C` and
`A` a `J`-sheaf of commutative rings. (1) Every section of `g⁻¹ A` over `U` is, on a
covering sieve of `U`, the image `r_p(x)` of a section `x` of `A` over some `V` along a
section `p` of `g⁻¹ h_V` (`cotangentPulledBackRingSections` for the identity of `g⁻¹ A`).
(2) For a map of ring sheaves `a : g⁻¹ A → A'`, the ring map attached to `a` and `p` is
the one attached to the identity followed by `a`. -/
@[blueprint "inverse_image_sections_locally_pulled_back"]
theorem ringedInverseImage_sections_locally_pulledBack
    (g : GeometricMorphism J K) (A : Sheaf J CommRingCat.{w}) :
    (∀ (U : D) (y : ((Sheaf.ringedInverseImage g).obj A).obj.obj (op U)),
      ∃ S ∈ K U, ∀ ⦃U' : D⦄ (f : U' ⟶ U), S f →
        ∃ (V : C) (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U'))
          (x : A.obj.obj (op V)),
          cotangentPulledBackRingSections g (𝟙 _) p x =
            ((Sheaf.ringedInverseImage g).obj A).obj.map f.op y) ∧
    (∀ {A' : Sheaf K CommRingCat.{w}} (a : (Sheaf.ringedInverseImage g).obj A ⟶ A')
      {V : C} {U : D}
      (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
      (x : A.obj.obj (op V)),
      cotangentPulledBackRingSections g a p x =
        a.hom.app (op U) (cotangentPulledBackRingSections g (𝟙 _) p x)) := by
  refine ⟨?_, ?_⟩
  · -- The underlying sheaf of sets of `A`, its sheafified representables, and the
    -- maps classifying their sections.
    let Sring : Sheaf K CommRingCat.{w} := (Sheaf.ringedInverseImage g).obj A
    let AU : Sheaf J (Type w) := (sheafCompose J (forget CommRingCat)).obj A
    let FSs : Sheaf K (Type w) := (sheafCompose K (forget CommRingCat)).obj Sring
    let Yf : (Σ (_ : Unit) (V : C), AU.obj.obj (op V)) → Sheaf J (Type w) :=
      fun i => (presheafToSheaf J (Type w)).obj (yoneda.obj i.2.1)
    let lv : ∀ {V : C} {X : Sheaf J (Type w)}, X.obj.obj (op V) →
        ((presheafToSheaf J (Type w)).obj (yoneda.obj V) ⟶ X) := fun z =>
      ((sheafificationAdjunction J (Type w)).homEquiv _ _).symm (yonedaEquiv.symm z)
    let c : ∀ i, Yf i ⟶ AU := fun i => lv i.2.2
    have hN : ∀ {V : C} {X X' : Sheaf J (Type w)} (φ : X ⟶ X') (z : X.obj.obj (op V)),
        lv (φ.hom.app (op V) z) = lv z ≫ φ := by
      intro V X X' φ z
      simp only [lv]
      rw [← yonedaEquiv_symm_naturality_right]
      exact (sheafificationAdjunction J _).homEquiv_naturality_right_symm _ _
    let canon : ∀ V : C,
        ((presheafToSheaf J (Type w)).obj (yoneda.obj V)).obj.obj (op V) := fun V =>
      yonedaEquiv (((sheafificationAdjunction J (Type w)).homEquiv _ _)
        (𝟙 ((presheafToSheaf J (Type w)).obj (yoneda.obj V))))
    have hcanon : ∀ {V : C} {X : Sheaf J (Type w)} (z : X.obj.obj (op V)),
        (lv z).hom.app (op V) (canon V) = z := by
      intro V X z
      have hlv_inj : Function.Injective
          (fun w : X.obj.obj (op V) =>
            lv (X := X) w) := by
        intro a b h
        have h2 := congrArg ((sheafificationAdjunction J (Type w)).homEquiv _ _) h
        simp only [lv, Equiv.apply_symm_apply] at h2
        exact yonedaEquiv.symm.injective h2
      apply hlv_inj
      have hlc : lv (X := (presheafToSheaf J (Type w)).obj (yoneda.obj V)) (canon V) = 𝟙 _ := by
        simp only [lv, canon, Equiv.symm_apply_apply]
      exact (hN (lv z) (canon V)).trans (by rw [hlc, Category.id_comp])
    -- The classifying maps are jointly locally surjective over `J`.
    have hLSJ : Sheaf.IsLocallySurjective (Sigma.desc c) := by
      refine ⟨?_⟩
      intro U s
      apply J.superset_covering _ (J.top_mem U)
      intro V f _
      refine ⟨(Sigma.ι Yf ⟨Unit.unit, V, AU.obj.map f.op s⟩).hom.app (op V) (canon V), ?_⟩
      have h1 : ((Sigma.desc c).hom.app (op V))
          ((Sigma.ι Yf ⟨Unit.unit, V, AU.obj.map f.op s⟩).hom.app (op V) (canon V)) =
          AU.obj.map f.op s := by
        have hcomp := congrArg (fun m => m.hom.app (op V) (canon V))
          (Sigma.ι_comp_desc c ⟨Unit.unit, V, AU.obj.map f.op s⟩)
        exact hcomp.trans (hcanon (AU.obj.map f.op s))
      exact h1
    have hEpiJ : Epi (Sigma.desc c) := (Sheaf.isLocallySurjective_iff_epi _).mp hLSJ
    -- Transport along `g.L`, which preserves epimorphisms and coproducts.
    have hEpiGL : Epi (g.L.map (Sigma.desc c)) := by
      letI : Functor.PreservesEpimorphisms g.L :=
        Functor.preservesEpimorphisms_of_adjunction g.adj
      letI : Epi (Sigma.desc c) := hEpiJ
      exact Functor.map_epi g.L _
    letI : PreservesColimitsOfSize.{w, w} g.L := g.adj.leftAdjoint_preservesColimits
    have hdescGL : Sigma.desc (fun i => g.L.map (c i)) =
        (PreservesCoproduct.iso g.L Yf).inv ≫ g.L.map (Sigma.desc c) := by
      rw [PreservesCoproduct.iso_inv]
      exact (sigmaComparison_map_desc g.L Yf AU c).symm
    have hEpiDescGL : Epi (Sigma.desc (fun i => g.L.map (c i))) := by
      rw [hdescGL]
      letI : Epi (g.L.map (Sigma.desc c)) := hEpiGL
      infer_instance
    let ιA : g.L.obj AU ⟶ FSs :=
      (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification g).hom.app A
    let d : ∀ i, g.L.obj (Yf i) ⟶ FSs := fun i => g.L.map (c i) ≫ ιA
    have hdescD : Sigma.desc d = Sigma.desc (fun i => g.L.map (c i)) ≫ ιA := by
      apply Sigma.hom_ext
      intro i
      rw [Sigma.ι_comp_desc, ← Category.assoc, Sigma.ι_comp_desc]
    have hEpiD : Epi (Sigma.desc d) := by
      rw [hdescD]
      letI : Epi (Sigma.desc (fun i => g.L.map (c i))) := hEpiDescGL
      haveI : IsIso ιA :=
        inferInstanceAs (IsIso ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification g).hom.app A))
      infer_instance
    have hLS : Sheaf.IsLocallySurjective (Sigma.desc d) :=
      (Sheaf.isLocallySurjective_iff_epi _).2 hEpiD
    -- The transpose of the identity on ring sheaves is the unit of `g.adj`
    -- on underlying sections (the checked calculation of probe11, h72).
    have ht_id : ∀ {V : C} (x : A.obj.obj (op V)),
        (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv A Sring
          (𝟙 Sring)).hom.app (op V)) x =
          ((g.adj.unit.app AU).hom.app (op V)) x := by
      intro V x
      letI : @BraidedCategory (Sheaf J (Type w)) _
          CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
        BraidedCategory.ofCartesianMonoidalCategory
      letI : @BraidedCategory (Sheaf K (Type w)) _
          CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
        BraidedCategory.ofCartesianMonoidalCategory
      let S := Sring
      let F := AU
      let UJ := (Sheaf.sheafCommRingEquivCommRingObj J).functor ⋙
        CommRingObjCat.forget (Sheaf J (Type w))
      let UK := (Sheaf.sheafCommRingEquivCommRingObj K).functor ⋙
        CommRingObjCat.forget (Sheaf K (Type w))
      have hagree := (Sheaf.RingedToposMorphism.ringedHomEquivalenceUnderlyingAgreement g A S).1 (𝟙 S)
      have hR : g.adj.homEquiv (UJ.obj A) (UK.obj S)
          ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification g).hom.app A ≫
            UK.map (𝟙 S)) =
        g.adj.homEquiv (UJ.obj A) (UK.obj S)
          ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification g).hom.app A) := by
        rw [show UK.map (𝟙 S) = 𝟙 (UK.obj S) from rfl]
        exact congrArg _ (Category.comp_id _)
      have hι : ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification g).hom.app A) =
          𝟙 (g.L.obj F) := by
        apply InducedCategory.hom_ext
        ext W z
        rfl
      have hΔ : ((Sheaf.RingedToposMorphism.underlyingDirectImageIdentification g).inv.app S) =
          𝟙 (((Sheaf.sheafCommRingEquivCommRingObj K).functor ⋙
            CommRingObjCat.forget (Sheaf K (Type w)) ⋙ g.R).obj S) := by
        apply InducedCategory.hom_ext
        ext W z
        rfl
      rw [hR, hι, hΔ] at hagree
      have hagree2 : (UJ.map (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv A S) (𝟙 S))) =
          g.adj.unit.app (UJ.obj A) :=
        ((Category.comp_id _).symm.trans hagree).trans
          ((Adjunction.homEquiv_apply g.adj (UJ.obj A) (UK.obj S) (𝟙 (g.L.obj F))).trans
            ((congrArg (fun h => g.adj.unit.app (UJ.obj A) ≫ h)
              (CategoryTheory.Functor.map_id g.R (g.L.obj F))).trans (Category.comp_id _)))
      have hcomp := congrArg (fun m => m.hom.app (op V) x) hagree2
      exact hcomp
    -- Evaluating the unit at a section of a sheafified representable.
    have heval_unit : ∀ {V : C} {U' : D} (x : AU.obj.obj (op V))
        (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U')),
        evaluateDirectImageSection g p ((g.adj.unit.app AU).hom.app (op V) x) =
          ((g.L.map (lv x)).hom.app (op U')) p := by
      intro V U' x p
      have hsymm : (g.adj.homEquiv ((presheafToSheaf J (Type w)).obj (yoneda.obj V))
            (g.L.obj AU)).symm (lv x ≫ g.adj.unit.app AU) = g.L.map (lv x) := by
        rw [Adjunction.homEquiv_symm_apply, CategoryTheory.Functor.map_comp,
          Category.assoc, Adjunction.left_triangle_components, Category.comp_id]
      show ((g.adj.homEquiv _ _).symm (lv ((g.adj.unit.app AU).hom.app (op V) x))).hom.app
          (op U') p = _
      exact congrArg (fun m => m.hom.app (op U') p)
        ((congrArg (g.adj.homEquiv _ _).symm (hN (g.adj.unit.app AU) x)).trans hsymm)
    -- The identification `g.L.obj AU ≅ FSs` is the identity on sections.
    have hιA : (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification g).hom.app A =
        𝟙 (g.L.obj AU) := by
      apply InducedCategory.hom_ext
      ext W z
      rfl
    have hιI : ∀ (W : D) (z : (g.L.obj AU).obj.obj (op W)),
        (((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification g).hom.app A).hom.app
          (op W)) z = z := by
      intro W z
      rw [hιA]
      rfl
    intro U y
    obtain ⟨S, hS, hSY⟩ := Stacks.CategoryTheory.Sheaf.exists_sieve_of_isLocallySurjective_sigmaDesc d hLS y
    refine ⟨S, hS, ?_⟩
    intro U' f hf
    obtain ⟨i, p, hp⟩ := hSY f hf
    refine ⟨i.2.1, p, i.2.2, ?_⟩
    have hspec : ∀ x, (cotangentPulledBackRingSections g (𝟙 Sring) p) x =
        evaluateDirectImageSection (F := FSs) g p
          ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv A Sring
            (𝟙 Sring)).hom.app (op i.2.1)) x) := fun x =>
      Classical.choose_spec (cotangentPulledBackRingSections_exists g (𝟙 Sring) p) x
    have hr : (cotangentPulledBackRingSections g (𝟙 Sring) p) i.2.2 =
        ((g.L.map (c i)).hom.app (op U')) p :=
      (hspec i.2.2).trans
        ((congrArg (evaluateDirectImageSection (F := FSs) g p) (ht_id i.2.2)).trans
          (heval_unit i.2.2 p))
    exact hr.trans ((hιI U' (((g.L.map (c i)).hom.app (op U')) p)).symm.trans (hp.trans rfl))
  · -- Second conjunct: the square lemma with `φ = 𝟙 A`, `φ' = a`.
    intro A' a V U p x
    have h := cotangentPulledBackRingSections_square g (φ := 𝟙 A) (φ' := a)
      (a := 𝟙 _) (b := a) (by simp) (p := p)
    have hx := DFunLike.congr_fun h x
    simpa using hx.symm

end HodgeAtoms.Stack
