module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackUnitGenerators

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite

universe v₁ u₁ u

section Span

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Sections of a sheaf of modules with generating sections lie locally in their span. -/
private theorem mem_span_of_generatingSections
    {N : SheafOfModules.{u} R} (σ : N.GeneratingSections) (Y : C) (x : N.val.obj (op Y)) :
    ∃ S ∈ J Y, ∀ ⦃Z : C⦄ (h : Z ⟶ Y), S h →
      (N.val.map h.op x : N.val.obj (op Z)) ∈
        Submodule.span (R.obj.obj (op Z)) (Set.range fun i => (σ.s i).eval (op Z)) := by
  let T : ∀ Y : Cᵒᵖ, Set (N.val.obj Y) := fun Y => Set.range fun i => (σ.s i).val Y
  have hmem : ∀ i Y, (σ.s i).val Y ∈ (Stacks.SheafOfModules.localSpan N T).obj Y :=
    fun i Y => Stacks.SheafOfModules.mem_localSpan ⟨i, rfl⟩
  let τ : σ.I → (Stacks.SheafOfModules.localSpan N T).toSheafOfModules.sections :=
    fun i => ⟨fun Y => ⟨(σ.s i).val Y, hmem i Y⟩,
      fun f => Subtype.ext ((σ.s i).property f)⟩
  have : Epi (Stacks.SheafOfModules.localSpan N T).ι := by
    have h : (Stacks.SheafOfModules.localSpan N T).toSheafOfModules.freeHomEquiv.symm τ ≫
        (Stacks.SheafOfModules.localSpan N T).ι = N.freeHomEquiv.symm σ.s := by
      rw [SheafOfModules.freeHomEquiv_symm_comp]
      rfl
    have := σ.epi
    exact epi_of_epi_fac h
  have hx := Stacks.SheafOfModules.mem_localSpan_of_epi_ι (T := T) x
  refine ⟨Stacks.SheafOfModules.spanSieve N T x,
    (Stacks.SheafOfModules.mem_localSpan_iff x).1 hx, fun Z h hh => ?_⟩
  have hle : (Stacks.SheafOfModules.spanSubmodule N T).obj (op Z) ≤
      Submodule.span (R.obj.obj (op Z)) (Set.range fun i => (σ.s i).eval (op Z)) := by
    refine Submodule.span_le.2 ?_
    rintro y ⟨Z₁, g, t, ⟨i, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨i, ((σ.s i).property g).symm⟩
  exact hle hh

omit [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- Restriction of a combination of global sections. -/
private theorem map_linearCombination_sections {N : SheafOfModules.{u} R} {I : Type u}
    (t : I → N.sections) {Y Y' : Cᵒᵖ} (f : Y ⟶ Y') (d : I →₀ R.obj.obj Y) :
    (N.val.map f (Finsupp.linearCombination (R.obj.obj Y)
        (fun i => (t i).eval Y) d) : N.val.obj Y') =
      Finsupp.linearCombination (R.obj.obj Y') (fun i => (t i).eval Y')
        (Finsupp.mapRange (R.obj.map f).hom (map_zero _) d) := by
  induction d using Finsupp.induction_linear with
  | zero =>
    rw [Finsupp.mapRange_zero]
    refine Eq.trans ?_ (map_zero
      (Finsupp.linearCombination (R.obj.obj Y') (fun i => (t i).eval Y'))).symm
    rw [map_zero (Finsupp.linearCombination (R.obj.obj Y) (fun i => (t i).eval Y))]
    exact map_zero (N.val.map f).hom
  | add a b ha hb =>
    rw [Finsupp.mapRange_add (map_add _),
      map_add (Finsupp.linearCombination (R.obj.obj Y') (fun i => (t i).eval Y')),
      ← ha, ← hb, map_add (Finsupp.linearCombination (R.obj.obj Y) (fun i => (t i).eval Y))]
    exact map_add (N.val.map f).hom _ _
  | single i a =>
    rw [Finsupp.mapRange_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single]
    refine (N.val.map_smul f a _).trans ?_
    exact congrArg (fun y => (R.obj.map f).hom a • y) ((t i).property f)

/-- The coordinates of a finite combination of the basis sections of a free sheaf are unique. -/
private theorem free_linearCombination_injective {I : Type u} (Y : Cᵒᵖ)
    (c₁ c₂ : I →₀ R.obj.obj Y)
    (h : Finsupp.linearCombination (R.obj.obj Y)
        (fun i => (SheafOfModules.freeSection (R := R) i).eval Y) c₁ =
      Finsupp.linearCombination (R.obj.obj Y)
        (fun i => (SheafOfModules.freeSection (R := R) i).eval Y) c₂) : c₁ = c₂ := by
  classical
  ext i
  let one : (SheafOfModules.unit R).sections :=
    ⟨fun Z => show (SheafOfModules.unit R).val.obj Z from (1 : R.obj.obj Z), fun f => map_one (R.obj.map f).hom⟩
  let nil : (SheafOfModules.unit R).sections :=
    ⟨fun Z => show (SheafOfModules.unit R).val.obj Z from (0 : R.obj.obj Z), fun f => map_zero (R.obj.map f).hom⟩
  let p : SheafOfModules.free (R := R) I ⟶ SheafOfModules.unit R :=
    (SheafOfModules.unit R).freeHomEquiv.symm (fun j => if j = i then one else nil)
  have hp : ∀ j, @Eq (R.obj.obj Y)
      (p.val.app Y ((SheafOfModules.freeSection (R := R) j).eval Y))
      (if j = i then 1 else 0) := by
    intro j
    have hj := congrArg (fun s : (SheafOfModules.unit R).sections => (s.val Y : R.obj.obj Y))
      (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection
        (M := SheafOfModules.unit R) (fun j => if j = i then one else nil) j)
    refine hj.trans ?_
    split <;> rfl
  have key : ∀ c : I →₀ R.obj.obj Y, @Eq (R.obj.obj Y)
      (p.val.app Y (Finsupp.linearCombination (R.obj.obj Y)
        (fun i => (SheafOfModules.freeSection (R := R) i).eval Y) c)) (c i) := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero =>
      rw [map_zero]
      exact map_zero (p.val.app Y).hom
    | add a b ha hb =>
      rw [map_add, Finsupp.add_apply, ← ha, ← hb]
      exact map_add (p.val.app Y).hom _ _
    | single j a =>
      rw [Finsupp.linearCombination_single, Finsupp.single_apply]
      refine ((p.val.app Y).hom.map_smul a _).trans ?_
      refine (congrArg (fun y : R.obj.obj Y => a * y) (hp j)).trans ?_
      by_cases hji : j = i
      · rw [ite_eq_left hji, ite_eq_left hji]
        exact mul_one a
      · rw [ite_eq_right hji, ite_eq_right hji]
        exact mul_zero a
  rw [← key c₁, ← key c₂, h]

end Span

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- A presentation of a sheaf of modules on the slice over `X` gives, at every `Z ⟶ X`,
generators which span locally and whose relations are locally generated by relations on
objects over `Z`. -/
@[blueprint "qc_presentation_local_relations"]
theorem presentation_local_generators_relations
    (M : SheafOfModules.{u} R) (X : C) (P : (M.over X).Presentation) (Z : C) (z : Z ⟶ X) :
    ∃ (I : Type u) (s : I → M.val.obj (op Z)),
      (∀ ⦃Z' : C⦄ (e : Z' ⟶ Z) (m : M.val.obj (op Z')), ∃ S ∈ J Z',
        ∀ ⦃Z'' : C⦄ (h : Z'' ⟶ Z'), S h →
          (M.val.map h.op m : M.val.obj (op Z'')) ∈ Submodule.span (R.obj.obj (op Z''))
            (Set.range fun i => (M.val.map (h ≫ e).op (s i) : M.val.obj (op Z'')))) ∧
      (∀ (Q : ∀ ⦃V : C⦄, (V ⟶ Z) → Prop),
        (∀ S ∈ J Z, Sieve.generate (fun V (v : V ⟶ Z) => S v ∧ Q v) ∈ J Z) →
        ∀ ⦃Z' : C⦄ (e : Z' ⟶ Z) (c : I →₀ R.obj.obj (op Z')),
          Finsupp.linearCombination (R.obj.obj (op Z'))
            (fun i => (M.val.map e.op (s i) : M.val.obj (op Z'))) c = 0 →
          ∃ S ∈ J Z', ∀ ⦃Z'' : C⦄ (h : Z'' ⟶ Z'), S h →
            Finsupp.mapRange (R.obj.map h.op).hom (map_zero _) c ∈
              Submodule.span (R.obj.obj (op Z''))
                {d' | ∃ (V : C) (v : V ⟶ Z) (a : Z'' ⟶ V) (d : I →₀ R.obj.obj (op V)),
                  Q v ∧ a ≫ v = h ≫ e ∧
                  Finsupp.linearCombination (R.obj.obj (op V))
                    (fun i => (M.val.map v.op (s i) : M.val.obj (op V))) d = 0 ∧
                  d' = Finsupp.mapRange (R.obj.map a.op).hom (map_zero _) d}) := by
  classical
  let N := M.over X
  let G := P.generators
  let F : SheafOfModules.{u} (R.over X) := SheafOfModules.free (R := R.over X) G.I
  let π : F ⟶ N := G.π
  have : Epi π := G.epi
  let s : G.I → M.val.obj (op Z) := fun i => (G.s i).val (op (Over.mk z))
  have hs : ∀ (i : G.I) ⦃Z' : C⦄ (e : Z' ⟶ Z),
      (M.val.map e.op (s i) : M.val.obj (op Z')) = (G.s i).val (op (Over.mk (e ≫ z))) :=
    fun i Z' e => (G.s i).property (Over.homMk e : Over.mk (e ≫ z) ⟶ Over.mk z).op
  refine ⟨G.I, s, ?_, ?_⟩
  · intro Z' e m
    obtain ⟨S, hS, hspan⟩ := mem_span_of_generatingSections (J := J.over X) G
      (Over.mk (e ≫ z)) m
    refine ⟨Sieve.overEquiv (Over.mk (e ≫ z)) S,
      (GrothendieckTopology.mem_over_iff J S).1 hS, fun Z'' h hh => ?_⟩
    have hh' := (Sieve.overEquiv_iff S h).1 hh
    have h1 := hspan _ hh'
    have hfam : (fun i => (M.val.map (h ≫ e).op (s i) : M.val.obj (op Z''))) =
        fun i => (G.s i).val (op (Over.mk (h ≫ e ≫ z))) := by
      funext i
      exact (G.s i).property (Over.homMk (h ≫ e) (Category.assoc _ _ _) :
        Over.mk (h ≫ e ≫ z) ⟶ Over.mk z).op
    rw [hfam]
    exact h1
  · intro Q hQ Z' e c hc
    let Y : Over X := Over.mk (e ≫ z)
    let ei : G.I → F.sections := fun i => SheafOfModules.freeSection (R := R.over X) i
    let lcF : ∀ (W : (Over X)ᵒᵖ), (G.I →₀ (R.over X).obj.obj W) → F.val.obj W := fun W d =>
      Finsupp.linearCombination ((R.over X).obj.obj W) (fun i => (ei i).eval W) d
    have hπ : ∀ (W : (Over X)ᵒᵖ) (d : G.I →₀ (R.over X).obj.obj W),
        (π.val.app W (lcF W d) : N.val.obj W) =
          Finsupp.linearCombination ((R.over X).obj.obj W)
            (fun i => (G.s i).eval W) d := by
      intro W d
      refine (Finsupp.apply_linearCombination _ (π.val.app W).hom _ d).trans ?_
      congr 2
      funext i
      exact congrArg (fun t : N.sections => (t.val W : N.val.obj W))
        (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection (M := N) G.s i)
    let x : F.val.obj (op Y) := lcF (op Y) c
    have hx : (π.val.app (op Y) x : N.val.obj (op Y)) = 0 := by
      refine (hπ (op Y) c).trans (Eq.trans ?_ hc)
      congr 2
      funext i
      exact (hs i e).symm
    have hker : ∃ k : (kernel π).val.obj (op Y), ((kernel.ι π).val.app (op Y) k :
        F.val.obj (op Y)) = x := by
      let Φ := SheafOfModules.forget (R.over X) ⋙
        PresheafOfModules.evaluation (R.over X).obj (op Y)
      let T : ShortComplex (SheafOfModules.{u} (R.over X)) :=
        ShortComplex.mk (kernel.ι π) π (kernel.condition π)
      have hT : T.Exact := ShortComplex.exact_of_f_is_kernel T (kernelIsKernel π)
      have : Mono T.f := inferInstanceAs (Mono (kernel.ι π))
      have h2 := hT.map_of_mono_of_preservesKernel Φ this inferInstance
      exact (ShortComplex.moduleCat_exact_iff _).1 h2 x hx
    obtain ⟨k, hk⟩ := hker
    obtain ⟨S, hS, hspan⟩ := mem_span_of_generatingSections (J := J.over X) P.relations Y k
    let r : P.relations.I → F.sections := fun j =>
      SheafOfModules.sectionsMap (kernel.ι π) (P.relations.s j)
    have hr : ∀ (j : P.relations.I) (W : (Over X)ᵒᵖ),
        (π.val.app W ((r j).val W : F.val.obj W) : N.val.obj W) = 0 := by
      intro j W
      exact congrArg (fun m : kernel π ⟶ N => (m.val.app W ((P.relations.s j).val W) :
        N.val.obj W)) (kernel.condition π)
    let freeGen : F.GeneratingSections :=
      { I := G.I
        s := ei
        epi := by
          have h1 : F.freeHomEquiv.symm ei = 𝟙 F := by
            rw [Equiv.symm_apply_eq]
          rw [h1]
          infer_instance }
    let Sj : P.relations.I → Sieve Z := fun j =>
      { arrows := fun V v => ∃ d : G.I →₀ (R.over X).obj.obj (op (Over.mk (v ≫ z))),
          lcF _ d = (r j).eval (op (Over.mk (v ≫ z)))
        downward_closed := by
          rintro V V' v ⟨d, hd⟩ a
          let f : Over.mk ((a ≫ v) ≫ z) ⟶ Over.mk (v ≫ z) :=
            Over.homMk a (Category.assoc _ _ _).symm
          refine ⟨Finsupp.mapRange ((R.over X).obj.map f.op).hom (map_zero _) d, ?_⟩
          refine (map_linearCombination_sections ei f.op d).symm.trans ?_
          exact (congrArg (fun y => F.val.map f.op y) hd).trans
            ((r j).property f.op) }
    have hSj : ∀ j, Sj j ∈ J Z := by
      intro j
      obtain ⟨T, hT, hTspan⟩ := mem_span_of_generatingSections (J := J.over X) freeGen
        (Over.mk z) ((r j).val (op (Over.mk z)))
      refine J.superset_covering ?_ ((GrothendieckTopology.mem_over_iff J T).1 hT)
      intro V v hv
      have hv' := (Sieve.overEquiv_iff T v).1 hv
      let f : Over.mk (v ≫ z) ⟶ Over.mk z := Over.homMk v rfl
      have h6 : (r j).eval (op (Over.mk (v ≫ z))) ∈
          Submodule.span ((R.over X).obj.obj (op (Over.mk (v ≫ z))))
            (Set.range fun i => (ei i).eval (op (Over.mk (v ≫ z)))) :=
        Eq.subst (motive := fun y => y ∈ Submodule.span _ _) ((r j).property f.op)
          (hTspan f hv')
      exact Finsupp.mem_span_range_iff_exists_finsupp.1 h6
    have main : ∀ ⦃Z'' : C⦄ (h : Z'' ⟶ Z'), Sieve.overEquiv Y S h → ∃ W ∈ J Z'',
        ∀ ⦃Z₃ : C⦄ (g : Z₃ ⟶ Z''), W g →
          Finsupp.mapRange (R.obj.map (g ≫ h).op).hom (map_zero _) c ∈
            Submodule.span (R.obj.obj (op Z₃))
              {d' | ∃ (V : C) (v : V ⟶ Z) (a : Z₃ ⟶ V) (d : G.I →₀ R.obj.obj (op V)),
                Q v ∧ a ≫ v = (g ≫ h) ≫ e ∧
                Finsupp.linearCombination (R.obj.obj (op V))
                  (fun i => (M.val.map v.op (s i) : M.val.obj (op V))) d = 0 ∧
                d' = Finsupp.mapRange (R.obj.map a.op).hom (map_zero _) d} := by
      intro Z'' h hh
      let Yh : Over X := Over.mk (h ≫ Y.hom)
      let fh : Yh ⟶ Y := Over.homMk h rfl
      have h1 := hspan fh ((Sieve.overEquiv_iff S h).1 hh)
      obtain ⟨w₀, hw₀⟩ : ∃ y : F.val.obj (op Yh), y = F.val.map fh.op x := ⟨_, rfl⟩
      have h2 : w₀ ∈
          Submodule.span ((R.over X).obj.obj (op Yh))
            (Set.range fun j => (r j).eval (op Yh)) := by
        have h3 := Submodule.apply_mem_span_image_of_mem_span
          ((kernel.ι π).val.app (op Yh)).hom h1
        rw [← Set.range_comp] at h3
        have h4 : ((kernel.ι π).val.app (op Yh)
              ((kernel π).val.map fh.op k) : F.val.obj (op Yh)) = F.val.map fh.op x :=
          (PresheafOfModules.naturality_apply (kernel.ι π).val fh.op k).trans
            (congrArg (fun y => (F.val.map fh.op y : F.val.obj (op Yh))) hk)
        exact (h4.trans hw₀.symm) ▸ h3
      obtain ⟨b, hb⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h2
      let W : Sieve Z'' := b.support.inf fun j =>
        (Sieve.generate (fun V (v : V ⟶ Z) => Sj j v ∧ Q v)).pullback (h ≫ e)
      have hW : W ∈ J Z'' := by
        refine Finset.inf_induction (p := fun T => T ∈ J Z'') (J.top_mem _)
          (fun a ha b hb => J.intersection_covering ha hb) (fun j _ => ?_)
        exact J.pullback_stable _ (hQ _ (hSj j))
      refine ⟨W, hW, fun Z₃ g hg => ?_⟩
      have hfac : ∀ j ∈ b.support, ∃ (V : C) (a : Z₃ ⟶ V) (v : V ⟶ Z),
          (Sj j v ∧ Q v) ∧ a ≫ v = g ≫ h ≫ e := by
        intro j hj
        have hle : W ≤ (Sieve.generate
            (fun V (v : V ⟶ Z) => Sj j v ∧ Q v)).pullback (h ≫ e) := Finset.inf_le hj
        exact hle _ hg
      choose V a v hvQ hav using hfac
      choose d hd using fun j (hj : j ∈ b.support) => (hvQ j hj).1
      let Y₃ : Over X := Over.mk (g ≫ Yh.hom)
      let fg : Y₃ ⟶ Yh := Over.homMk g rfl
      let fa : ∀ (j) (hj : j ∈ b.support), Y₃ ⟶ Over.mk (v j hj ≫ z) := fun j hj =>
        Over.homMk (a j hj) (by
          show a j hj ≫ v j hj ≫ z = g ≫ h ≫ e ≫ z
          rw [reassoc_of% (hav j hj)])
      let dd : P.relations.I → (G.I →₀ (R.over X).obj.obj (op Y₃)) := fun j =>
        if hj : j ∈ b.support then
          Finsupp.mapRange ((R.over X).obj.map (fa j hj).op).hom (map_zero _) (d j hj)
        else 0
      have hdd : ∀ j ∈ b.support, lcF (op Y₃) (dd j) = (r j).eval (op Y₃) := by
        intro j hj
        simp only [dd, dite_eq_left hj]
        refine (map_linearCombination_sections ei (fa j hj).op (d j hj)).symm.trans ?_
        exact (congrArg (fun y => F.val.map (fa j hj).op y) (hd j hj)).trans
          ((r j).property (fa j hj).op)
      let c₃ : G.I →₀ (R.over X).obj.obj (op Y₃) :=
        Finsupp.mapRange ((R.over X).obj.map fg.op).hom (map_zero _)
          (Finsupp.mapRange ((R.over X).obj.map fh.op).hom (map_zero _) c)
      have hc₃ : c₃ = ∑ j ∈ b.support,
          (((R.over X).obj.map fg.op).hom (b j) : (R.over X).obj.obj (op Y₃)) • dd j := by
        refine free_linearCombination_injective (R := R.over X) (op Y₃) _ _ ?_
        show lcF (op Y₃) c₃ = lcF (op Y₃) _
        have e1 : lcF (op Y₃) c₃ = F.val.map fg.op (F.val.map fh.op x) := by
          refine (map_linearCombination_sections ei fg.op _).symm.trans ?_
          exact congrArg (fun y => (F.val.map fg.op y : F.val.obj (op Y₃)))
            (map_linearCombination_sections ei fh.op c).symm
        have e2 : (F.val.map fg.op (F.val.map fh.op x) : F.val.obj (op Y₃)) =
            ∑ j ∈ b.support, (((R.over X).obj.map fg.op).hom (b j) :
              (R.over X).obj.obj (op Y₃)) • (r j).eval (op Y₃) := by
          rw [← hw₀, ← hb, Finsupp.sum]
          refine (map_sum (F.val.map fg.op).hom _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
          refine (F.val.map_smul fg.op _ _).trans ?_
          exact congrArg (fun y : F.val.obj (op Y₃) =>
            (((R.over X).obj.map fg.op).hom (b j) : (R.over X).obj.obj (op Y₃)) • y)
            ((r j).property fg.op)
        refine e1.trans (e2.trans ?_)
        simp only [lcF, map_sum, map_smul]
        exact Finset.sum_congr rfl fun j hj => congrArg (fun y : F.val.obj (op Y₃) =>
          (((R.over X).obj.map fg.op).hom (b j) : (R.over X).obj.obj (op Y₃)) • y)
          (hdd j hj).symm
      have hcomp : Finsupp.mapRange (R.obj.map (g ≫ h).op).hom (map_zero _) c = c₃ := by
        ext i
        show (R.obj.map (g ≫ h).op).hom (c i) =
          (R.obj.map g.op).hom ((R.obj.map h.op).hom (c i))
        rw [op_comp, R.obj.map_comp]
        rfl
      rw [hcomp, hc₃]
      refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨V j hj, v j hj, a j hj, d j hj, (hvQ j hj).2, ?_, ?_, ?_⟩
      · rw [Category.assoc]
        exact hav j hj
      · have h5 := (hπ (op (Over.mk (v j hj ≫ z))) (d j hj)).symm.trans
          ((congrArg (fun y => (π.val.app (op (Over.mk (v j hj ≫ z))) y : N.val.obj _))
            (hd j hj)).trans (hr j _))
        refine Eq.trans ?_ h5
        congr 2
        funext i
        exact hs i (v j hj)
      · simp only [dd, dite_eq_left hj]
        rfl
    choose W hW hmain using main
    refine ⟨Sieve.bind (Sieve.overEquiv Y S).arrows (fun Z'' h hh => W h hh),
      J.bind_covering ((GrothendieckTopology.mem_over_iff J S).1 hS) (fun Z'' h hh => hW h hh), ?_⟩
    rintro Z₃ f ⟨Z'', g, h, hh, hg, rfl⟩
    exact hmain h hh g hg

end HodgeAtoms.Stack
