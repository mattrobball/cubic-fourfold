module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
public import StacksFrontier.Algebra.Category.Grp.Products
import TauCeti.Algebra.Category.Grp.Preadditive

public section

open CategoryTheory Limits Opposite TopologicalSpace Bundle
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Step 1 of assessment 627 for `connection_log_c1_class`: the frames on the cover give a
degree-zero Cech cochain of the middle sheaf of a frame extension whose degree components are
the constant `1`, and whose Cech differential is `-Ext.f(g)` for the transition units `g`. -/
@[blueprint "connection_log_frame"]
theorem connectionLogFrame {n : ℕ} {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    {E : Y → Type} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E]
    [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin n → ℂ)]
    (Ext : FrameExtension n Y E)
    {κ : Type} (U : κ → Opens (TopCat.of Y))
    (s : ∀ j, LocalFrame n Y E (U j))
    (g : ∀ a : Fin 2 → κ,
      ((CategoryTheory.Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology (TopCat.of Y))).obj
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.obj
        (op (∏ᶜ (U ∘ a))))
    (hscale : ∀ (a : Fin 2 → κ) (x : (∏ᶜ (U ∘ a) : Opens (TopCat.of Y))),
      (s (a 0)).toSection ⟨x.1, (Pi.π (U ∘ a) 0).le x.2⟩ =
        (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin n → ℂ) _
          (op (∏ᶜ (U ∘ a))) (Additive.toMul (g a)).val x) •
          (s (a 1)).toSection ⟨x.1, (Pi.π (U ∘ a) 1).le x.2⟩) :
    ∃ σ : ↑(((cechComplexFunctor U).obj Ext.X.obj).X 0),
      (∀ a : Fin 1 → κ,
        Ext.g.hom.app (op (∏ᶜ (U ∘ a)))
            ((Pi.π (fun a : Fin 1 → κ => Ext.X.obj.obj (op (∏ᶜ (U ∘ a)))) a).hom σ) =
          ((constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).obj
            (AddCommGrpCat.of (ULift.{0} ℤ))).obj.map (Limits.terminal.from (∏ᶜ (U ∘ a))).op
            (((constantSheafAdj (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat
              Limits.terminalIsTerminal).unit.app (AddCommGrpCat.of (ULift.{0} ℤ)))
                (ULift.up 1))) ∧
      (((cechComplexFunctor U).obj Ext.X.obj).d 0 1).hom σ =
        -(((cechComplexFunctor U).map Ext.f.hom).f 1).hom
          ((Stacks.AddCommGrpCat.piIsoPi
            (fun a : Fin 2 → κ =>
              ((CategoryTheory.Sheaf.additiveUnitsFunctor
                (Opens.grothendieckTopology (TopCat.of Y))).obj
                (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.obj
                (op (∏ᶜ (U ∘ a))))).inv g) := by
  classical
  have hrestr : ∀ (V Uo : Opens (TopCat.of Y)) (h : V ≤ Uo) (s0 : LocalFrame n Y E Uo),
      ∃ t : LocalFrame n Y E V,
        ∀ x : V, t.toSection x = s0.toSection ⟨x.1, h x.2⟩ := by
    intro V Uo h s0
    refine ⟨LocalFrame.mk (fun x => s0.toSection (Opens.inclusion h x)) ?_,
      fun x => rfl⟩
    let _ : ∀ x, AddCommGroup (E x) := fun _ => Module.addCommMonoidToAddCommGroup ℂ
    exact (s0.isLocalFrameOn.mono h).congr fun _ x hx => by
      have hxV : x ∈ V := hx
      have hxU : x ∈ Uo := h hxV
      simp only [hxV, hxU, ↓reduceDIte]
  have hframe1ex : ∀ a : Fin 1 → κ, ∃ t : LocalFrame n Y E (∏ᶜ (U ∘ a)),
      ∀ x : (∏ᶜ (U ∘ a) : Opens (TopCat.of Y)),
        t.toSection x =
          (s (a 0)).toSection ⟨x.1, (Pi.π (U ∘ a) 0).le x.2⟩ :=
    fun a => hrestr _ _ (Pi.π (U ∘ a) 0).le (s (a 0))
  choose frame1 hframe1 using hframe1ex
  have hframe2ex : ∀ (a : Fin 2 → κ) (i : Fin 2),
      ∃ t : LocalFrame n Y E (∏ᶜ (U ∘ a)),
        ∀ x : (∏ᶜ (U ∘ a) : Opens (TopCat.of Y)),
          t.toSection x =
            (s (a i)).toSection ⟨x.1, (Pi.π (U ∘ a) i).le x.2⟩ :=
    fun a i => hrestr _ _ (Pi.π (U ∘ a) i).le (s (a i))
  choose frame2 hframe2 using hframe2ex
  let σ : ↑(((cechComplexFunctor U).obj Ext.X.obj).X 0) :=
    (Stacks.AddCommGrpCat.piIsoPi
      (fun a : Fin 1 → κ => Ext.X.obj.obj (op (∏ᶜ (U ∘ a))))).inv
      (fun a => Ext.frameSection (∏ᶜ (U ∘ a)) (frame1 a))
  have hσπ : ∀ a : Fin 1 → κ,
      (Pi.π (fun a : Fin 1 → κ => Ext.X.obj.obj (op (∏ᶜ (U ∘ a)))) a).hom σ =
        Ext.frameSection (∏ᶜ (U ∘ a)) (frame1 a) := by
    intro a
    dsimp only [σ]
    rw [← Stacks.AddCommGrpCat.piIsoPi_hom_apply]
    exact congrArg
      (fun g : ∀ b : Fin 1 → κ,
        ↑(Ext.X.obj.obj (op (∏ᶜ (U ∘ b)))) => g a)
      (CategoryTheory.Iso.inv_hom_id_apply
        (Stacks.AddCommGrpCat.piIsoPi
          (fun b : Fin 1 → κ => Ext.X.obj.obj (op (∏ᶜ (U ∘ b)))))
        (fun b => Ext.frameSection (∏ᶜ (U ∘ b)) (frame1 b)))
  refine ⟨σ, ?_, ?_⟩
  · intro a
    rw [hσπ a]
    exact Ext.degree_one (∏ᶜ (U ∘ a)) (frame1 a)
  · -- The differential, component by component.
    have hgπ : ∀ a : Fin 2 → κ,
        (Pi.π (fun a : Fin 2 → κ =>
            ((CategoryTheory.Sheaf.additiveUnitsFunctor
              (Opens.grothendieckTopology (TopCat.of Y))).obj
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.obj
              (op (∏ᶜ (U ∘ a)))) a).hom
          ((Stacks.AddCommGrpCat.piIsoPi
            (fun a : Fin 2 → κ =>
              ((CategoryTheory.Sheaf.additiveUnitsFunctor
                (Opens.grothendieckTopology (TopCat.of Y))).obj
                (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.obj
                (op (∏ᶜ (U ∘ a))))).inv g) = g a := by
      intro a
      rw [← Stacks.AddCommGrpCat.piIsoPi_hom_apply]
      exact congrArg
        (fun h : ∀ b : Fin 2 → κ,
          ↑(((CategoryTheory.Sheaf.additiveUnitsFunctor
            (Opens.grothendieckTopology (TopCat.of Y))).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.obj
            (op (∏ᶜ (U ∘ b)))) => h a)
        (CategoryTheory.Iso.inv_hom_id_apply _ _)
    have hcomp : ∀ a : Fin 2 → κ,
        (Pi.π (fun a : Fin 2 → κ => Ext.X.obj.obj (op (∏ᶜ (U ∘ a)))) a).hom
            ((((cechComplexFunctor U).obj Ext.X.obj).d 0 1).hom σ) =
          (Pi.π (fun a : Fin 2 → κ => Ext.X.obj.obj (op (∏ᶜ (U ∘ a)))) a).hom
            (-(((cechComplexFunctor U).map Ext.f.hom).f 1).hom
              ((Stacks.AddCommGrpCat.piIsoPi
                (fun a : Fin 2 → κ =>
                  ((CategoryTheory.Sheaf.additiveUnitsFunctor
                    (Opens.grothendieckTopology (TopCat.of Y))).obj
                    (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.obj
                    (op (∏ᶜ (U ∘ a))))).inv g)) := by
      intro a
      have hscale' : Ext.frameSection (∏ᶜ (U ∘ a)) (frame2 a 0) =
          Ext.f.hom.app (op (∏ᶜ (U ∘ a))) (g a) +
            Ext.frameSection (∏ᶜ (U ∘ a)) (frame2 a 1) := by
        apply Ext.scale_frame
        intro x
        rw [hframe2 a 0 x, hframe2 a 1 x]
        exact hscale a x
      have hmorph : ∀ j : Fin 2,
          (Pi.π (fun a : Fin 1 → κ => Ext.X.obj.obj (op (∏ᶜ (U ∘ a))))
              (a ∘ j.succAbove) ≫
            Ext.X.obj.map
              (Pi.lift (fun x => Pi.π (fun j' => U (a j')) (j.succAbove x))).op).hom σ =
            Ext.frameSection (∏ᶜ (U ∘ a)) (frame2 a (j.succAbove 0)) := by
        intro j
        rw [CategoryTheory.ConcreteCategory.comp_apply, hσπ]
        have hφ : homOfLE (leOfHom
              (Pi.lift (fun x => Pi.π (fun j' => U (a j')) (j.succAbove x)))) =
            Pi.lift (fun x => Pi.π (fun j' => U (a j')) (j.succAbove x)) :=
          Subsingleton.elim _ _
        rw [← hφ]
        apply Ext.restrict_frame
        intro x
        rw [hframe2 a (j.succAbove 0) x, hframe1 (a ∘ j.succAbove)
          ⟨x.1, (leOfHom
            (Pi.lift (fun x => Pi.π (fun j' => U (a j')) (j.succAbove x)))) x.2⟩]
        exact rfl
      have hdπ : ((cechComplexFunctor U).obj Ext.X.obj).d 0 1 ≫
            Pi.π (fun a : Fin 2 → κ => Ext.X.obj.obj (op (∏ᶜ (U ∘ a)))) a =
          ∑ j : Fin 2, (-1 : ℤ) ^ (j : ℕ) •
            (Pi.π (fun a : Fin 1 → κ => Ext.X.obj.obj (op (∏ᶜ (U ∘ a))))
                (a ∘ j.succAbove) ≫
              Ext.X.obj.map
                (Pi.lift (fun x => Pi.π (fun j' => U (a j')) (j.succAbove x))).op) :=
        TauCeti.CategoryTheory.cechComplexFunctor_obj_d_comp_π U Ext.X.obj 0 a
      have happ : (Pi.π (fun a : Fin 2 → κ =>
              Ext.X.obj.obj (op (∏ᶜ (U ∘ a)))) a).hom
            ((((cechComplexFunctor U).obj Ext.X.obj).d 0 1).hom σ) =
          (∑ j : Fin 2, (-1 : ℤ) ^ (j : ℕ) •
            (Pi.π (fun a : Fin 1 → κ => Ext.X.obj.obj (op (∏ᶜ (U ∘ a))))
                (a ∘ j.succAbove) ≫
              Ext.X.obj.map
                (Pi.lift (fun x => Pi.π (fun j' => U (a j')) (j.succAbove x))).op)).hom σ := by
        trans ((((cechComplexFunctor U).obj Ext.X.obj).d 0 1 ≫
          Pi.π (fun a : Fin 2 → κ => Ext.X.obj.obj (op (∏ᶜ (U ∘ a)))) a).hom σ)
        · exact (CategoryTheory.ConcreteCategory.comp_apply _ _ _).symm
        · exact CategoryTheory.ConcreteCategory.congr_hom hdπ σ
      have hRHS : (Pi.π (fun a : Fin 2 → κ =>
              Ext.X.obj.obj (op (∏ᶜ (U ∘ a)))) a).hom
            (-(((cechComplexFunctor U).map Ext.f.hom).f 1).hom
              ((Stacks.AddCommGrpCat.piIsoPi
                (fun a : Fin 2 → κ =>
                  ((CategoryTheory.Sheaf.additiveUnitsFunctor
                    (Opens.grothendieckTopology (TopCat.of Y))).obj
                    (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.obj
                    (op (∏ᶜ (U ∘ a))))).inv g)) =
          -Ext.f.hom.app (op (∏ᶜ (U ∘ a))) (g a) := by
        have hneg : (Pi.π (fun a : Fin 2 → κ =>
                Ext.X.obj.obj (op (∏ᶜ (U ∘ a)))) a).hom
              (-(((cechComplexFunctor U).map Ext.f.hom).f 1).hom
                ((Stacks.AddCommGrpCat.piIsoPi
                  (fun a : Fin 2 → κ =>
                    ((CategoryTheory.Sheaf.additiveUnitsFunctor
                      (Opens.grothendieckTopology (TopCat.of Y))).obj
                      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.obj
                      (op (∏ᶜ (U ∘ a))))).inv g)) =
            -((Pi.π (fun a : Fin 2 → κ =>
                Ext.X.obj.obj (op (∏ᶜ (U ∘ a)))) a).hom
              ((((cechComplexFunctor U).map Ext.f.hom).f 1).hom
                ((Stacks.AddCommGrpCat.piIsoPi
                  (fun a : Fin 2 → κ =>
                    ((CategoryTheory.Sheaf.additiveUnitsFunctor
                      (Opens.grothendieckTopology (TopCat.of Y))).obj
                      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.obj
                      (op (∏ᶜ (U ∘ a))))).inv g))) :=
          map_neg _ _
        have hmap : ((cechComplexFunctor U).map Ext.f.hom).f 1 ≫
              Pi.π (fun a : Fin 2 → κ => Ext.X.obj.obj (op (∏ᶜ (U ∘ a)))) a =
            Pi.π (fun a : Fin 2 → κ =>
                ((CategoryTheory.Sheaf.additiveUnitsFunctor
                  (Opens.grothendieckTopology (TopCat.of Y))).obj
                  (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.obj
                  (op (∏ᶜ (U ∘ a)))) a ≫
              (Ext.f.hom.app (op (∏ᶜ (U ∘ a)))) :=
          TauCeti.CategoryTheory.cechComplexFunctor_map_f_π U _ Ext.f.hom 1 a
        have happ2 : (Pi.π (fun a : Fin 2 → κ =>
                Ext.X.obj.obj (op (∏ᶜ (U ∘ a)))) a).hom
              ((((cechComplexFunctor U).map Ext.f.hom).f 1).hom
                ((Stacks.AddCommGrpCat.piIsoPi
                  (fun a : Fin 2 → κ =>
                    ((CategoryTheory.Sheaf.additiveUnitsFunctor
                      (Opens.grothendieckTopology (TopCat.of Y))).obj
                      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.obj
                      (op (∏ᶜ (U ∘ a))))).inv g)) =
            Ext.f.hom.app (op (∏ᶜ (U ∘ a)))
              ((Pi.π (fun a : Fin 2 → κ =>
                  ((CategoryTheory.Sheaf.additiveUnitsFunctor
                    (Opens.grothendieckTopology (TopCat.of Y))).obj
                    (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.obj
                    (op (∏ᶜ (U ∘ a)))) a).hom
                ((Stacks.AddCommGrpCat.piIsoPi
                  (fun a : Fin 2 → κ =>
                    ((CategoryTheory.Sheaf.additiveUnitsFunctor
                      (Opens.grothendieckTopology (TopCat.of Y))).obj
                      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.obj
                      (op (∏ᶜ (U ∘ a))))).inv g)) := by
          trans ((((cechComplexFunctor U).map Ext.f.hom).f 1 ≫
              Pi.π (fun a : Fin 2 → κ =>
                Ext.X.obj.obj (op (∏ᶜ (U ∘ a)))) a).hom
              ((Stacks.AddCommGrpCat.piIsoPi
                (fun a : Fin 2 → κ =>
                  ((CategoryTheory.Sheaf.additiveUnitsFunctor
                    (Opens.grothendieckTopology (TopCat.of Y))).obj
                    (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.obj
                    (op (∏ᶜ (U ∘ a))))).inv g))
          · exact (CategoryTheory.ConcreteCategory.comp_apply _ _ _).symm
          · exact (CategoryTheory.ConcreteCategory.congr_hom hmap _).trans
              (CategoryTheory.ConcreteCategory.comp_apply _ _ _)
        rw [hneg, happ2, hgπ]
      have hz0 : ((-1 : ℤ) ^ ((0 : Fin 2) : ℕ) : ℤ) = 1 := by decide
      have hz1 : ((-1 : ℤ) ^ ((1 : Fin 2) : ℕ) : ℤ) = -1 := by decide
      have h00 : (0 : Fin 2).succAbove (0 : Fin 1) = 1 := by decide
      have h10 : (1 : Fin 2).succAbove (0 : Fin 1) = 0 := by decide
      calc (Pi.π (fun a : Fin 2 → κ => Ext.X.obj.obj (op (∏ᶜ (U ∘ a)))) a).hom
              ((((cechComplexFunctor U).obj Ext.X.obj).d 0 1).hom σ)
          = (∑ j : Fin 2, (-1 : ℤ) ^ (j : ℕ) •
              (Pi.π (fun a : Fin 1 → κ => Ext.X.obj.obj (op (∏ᶜ (U ∘ a))))
                  (a ∘ j.succAbove) ≫
                Ext.X.obj.map
                  (Pi.lift (fun x => Pi.π (fun j' => U (a j'))
                    (j.succAbove x))).op)).hom σ := happ
        _ = Ext.frameSection (∏ᶜ (U ∘ a)) (frame2 a 1) -
              Ext.frameSection (∏ᶜ (U ∘ a)) (frame2 a 0) := by
            rw [AddCommGrpCat.sum_apply]
            simp only [Fin.sum_univ_two, AddCommGrpCat.hom_zsmul,
              AddMonoidHom.zsmul_apply, hz0, hz1, one_zsmul, neg_zsmul,
              sub_eq_add_neg]
            rw [hmorph 0, hmorph 1]
            simp only [h00, h10]
        _ = -Ext.f.hom.app (op (∏ᶜ (U ∘ a))) (g a) := by
            rw [hscale']
            abel
        _ = (Pi.π (fun a : Fin 2 → κ => Ext.X.obj.obj (op (∏ᶜ (U ∘ a)))) a).hom
              (-(((cechComplexFunctor U).map Ext.f.hom).f 1).hom
                ((Stacks.AddCommGrpCat.piIsoPi
                  (fun a : Fin 2 → κ =>
                    ((CategoryTheory.Sheaf.additiveUnitsFunctor
                      (Opens.grothendieckTopology (TopCat.of Y))).obj
                      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.obj
                      (op (∏ᶜ (U ∘ a))))).inv g)) := hRHS.symm
    have hfun : (Stacks.AddCommGrpCat.piIsoPi
          (fun a : Fin 2 → κ => Ext.X.obj.obj (op (∏ᶜ (U ∘ a))))).hom.hom
          ((((cechComplexFunctor U).obj Ext.X.obj).d 0 1).hom σ) =
        (Stacks.AddCommGrpCat.piIsoPi
          (fun a : Fin 2 → κ => Ext.X.obj.obj (op (∏ᶜ (U ∘ a))))).hom.hom
          (-(((cechComplexFunctor U).map Ext.f.hom).f 1).hom
            ((Stacks.AddCommGrpCat.piIsoPi
              (fun a : Fin 2 → κ =>
                ((CategoryTheory.Sheaf.additiveUnitsFunctor
                  (Opens.grothendieckTopology (TopCat.of Y))).obj
                  (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.obj
                  (op (∏ᶜ (U ∘ a))))).inv g)) := by
      funext a
      have e1 : (Stacks.AddCommGrpCat.piIsoPi
            (fun a : Fin 2 → κ => Ext.X.obj.obj (op (∏ᶜ (U ∘ a))))).hom.hom
            ((((cechComplexFunctor U).obj Ext.X.obj).d 0 1).hom σ) a =
          (Pi.π (fun a : Fin 2 → κ =>
            Ext.X.obj.obj (op (∏ᶜ (U ∘ a)))) a).hom
            ((((cechComplexFunctor U).obj Ext.X.obj).d 0 1).hom σ) :=
        Stacks.AddCommGrpCat.piIsoPi_hom_apply _ _ _
      have e2 : (Stacks.AddCommGrpCat.piIsoPi
            (fun a : Fin 2 → κ => Ext.X.obj.obj (op (∏ᶜ (U ∘ a))))).hom.hom
            (-(((cechComplexFunctor U).map Ext.f.hom).f 1).hom
              ((Stacks.AddCommGrpCat.piIsoPi
                (fun a : Fin 2 → κ =>
                  ((CategoryTheory.Sheaf.additiveUnitsFunctor
                    (Opens.grothendieckTopology (TopCat.of Y))).obj
                    (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.obj
                    (op (∏ᶜ (U ∘ a))))).inv g)) a =
          (Pi.π (fun a : Fin 2 → κ =>
            Ext.X.obj.obj (op (∏ᶜ (U ∘ a)))) a).hom
            (-(((cechComplexFunctor U).map Ext.f.hom).f 1).hom
              ((Stacks.AddCommGrpCat.piIsoPi
                (fun a : Fin 2 → κ =>
                  ((CategoryTheory.Sheaf.additiveUnitsFunctor
                    (Opens.grothendieckTopology (TopCat.of Y))).obj
                    (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.obj
                    (op (∏ᶜ (U ∘ a))))).inv g)) :=
        Stacks.AddCommGrpCat.piIsoPi_hom_apply _ _ _
      rw [e1, e2]
      exact hcomp a
    have hinj := congrArg (Stacks.AddCommGrpCat.piIsoPi
      (fun a : Fin 2 → κ => Ext.X.obj.obj (op (∏ᶜ (U ∘ a))))).inv.hom hfun
    have e1 : (Stacks.AddCommGrpCat.piIsoPi
          (fun a : Fin 2 → κ => Ext.X.obj.obj (op (∏ᶜ (U ∘ a))))).inv.hom
          ((Stacks.AddCommGrpCat.piIsoPi
            (fun a : Fin 2 → κ => Ext.X.obj.obj (op (∏ᶜ (U ∘ a))))).hom.hom
            ((((cechComplexFunctor U).obj Ext.X.obj).d 0 1).hom σ)) =
        ((((cechComplexFunctor U).obj Ext.X.obj).d 0 1).hom σ) :=
      CategoryTheory.Iso.hom_inv_id_apply _ _
    have e2 : (Stacks.AddCommGrpCat.piIsoPi
          (fun a : Fin 2 → κ => Ext.X.obj.obj (op (∏ᶜ (U ∘ a))))).inv.hom
          ((Stacks.AddCommGrpCat.piIsoPi
            (fun a : Fin 2 → κ => Ext.X.obj.obj (op (∏ᶜ (U ∘ a))))).hom.hom
            (-(((cechComplexFunctor U).map Ext.f.hom).f 1).hom
              ((Stacks.AddCommGrpCat.piIsoPi
                (fun a : Fin 2 → κ =>
                  ((CategoryTheory.Sheaf.additiveUnitsFunctor
                    (Opens.grothendieckTopology (TopCat.of Y))).obj
                    (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.obj
                    (op (∏ᶜ (U ∘ a))))).inv g))) =
        (-(((cechComplexFunctor U).map Ext.f.hom).f 1).hom
          ((Stacks.AddCommGrpCat.piIsoPi
            (fun a : Fin 2 → κ =>
              ((CategoryTheory.Sheaf.additiveUnitsFunctor
                (Opens.grothendieckTopology (TopCat.of Y))).obj
                (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.obj
                (op (∏ᶜ (U ∘ a))))).inv g)) :=
      CategoryTheory.Iso.hom_inv_id_apply _ _
    rw [e1, e2] at hinj
    exact hinj

end HodgeAtoms
