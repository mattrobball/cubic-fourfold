module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence_helpers
public import Other.AlgebraicTopology.Sheaf.MapOfLocalStalks
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.Topology.Sheaves.Sheafify
public import StacksFrontier.Algebra.Category.Grp.Products
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
import TauCeti.Algebra.Category.Grp.Preadditive

public section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Step 1 (triple-overlap part) of assessment 657 for `connection_log_c1_class`:
if the pointwise coboundary identity from `connectionLogLiftedCoboundary` holds for
`h`, then the Cech differential of `h` is `S.f` applied to `rho^{-1}` of the integer
cocycle. -/
@[blueprint "connection_log_triple_identity"]
theorem connectionLogTripleIdentity {n : ℕ} (Y : Type) [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    {κ : Type} (U : κ → Opens (TopCat.of Y))
    (z : ((cechComplexFunctor U).obj
      (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj).cycles 2)
    (ρ : (exponentialSequence n Y).X₁ ≅
      TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ))
    (hρ : ρ = (constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).mapIso
      AddEquiv.ulift.toAddCommGrpIso)
    (h : ↑(((cechComplexFunctor U).obj (exponentialSequence n Y).X₂.obj).X 1))
    (hhδ : ∀ (s : Fin 3 → κ) (y : Y) (hy : y ∈ ∏ᶜ (U ∘ s)),
      (show (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj
          (op (∏ᶜ (U ∘ s))) from
        (Pi.π (fun a : Fin 3 → κ => (exponentialSequence n Y).X₂.obj.obj (op (∏ᶜ (U ∘ a)))) s).hom
          ((((cechComplexFunctor U).obj (exponentialSequence n Y).X₂.obj).d 1 2).hom h)) ⟨y, hy⟩ =
        (((TopCat.Sheaf.constantSheafStalkIso (X := TopCat.of Y) (AddCommGrpCat.of ℤ) y).inv
          (TopCat.Presheaf.germ
            (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj (∏ᶜ (U ∘ s)) y hy
            ((Pi.π (fun a : Fin 3 → κ =>
                (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj.obj
                  (op (∏ᶜ (U ∘ a)))) s).hom
              (((cechComplexFunctor U).obj
                (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj).iCycles 2 z))) : ℤ) : ℂ)) :
    ((((cechComplexFunctor U).obj (exponentialSequence n Y).X₂.obj).d 1 2).hom h =
      (((cechComplexFunctor U).map (exponentialSequence n Y).f.hom).f 2).hom
        ((((cechComplexFunctor U).map ρ.inv.hom).f 2).hom
          (((cechComplexFunctor U).obj
            (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj).iCycles 2 z))) := by
  classical
  have htop : ∀ y : Y, y ∈ (⊤ : Opens (TopCat.of Y)) := fun y => Opens.mem_top y
  have hstep : ∀ (V : Opens (TopCat.of Y)) (y : Y) (hy : y ∈ V) (k : ℤ)
      (t : (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj.obj (op V)),
      (TopCat.Sheaf.constantSheafStalkIso (X := TopCat.of Y) (AddCommGrpCat.of ℤ) y).inv
          (TopCat.Presheaf.germ
            (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj V y hy t) = k →
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin n → ℂ) Y (op V)
          ((exponentialSequence n Y).f.hom.app (op V) (ρ.inv.hom.app (op V) t)) ⟨y, hy⟩ =
        (k : ℂ) := by
    intro V y hy k t ht
    have h2 : TopCat.Presheaf.germ
          (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj V y hy t =
        (CategoryTheory.ConcreteCategory.hom
          (TopCat.Sheaf.constantSheafStalkIso (X := TopCat.of Y) (AddCommGrpCat.of ℤ) y).hom) k := by
      rw [← ht]
      exact (CategoryTheory.Iso.inv_hom_id_apply _ _).symm
    have h3 : (CategoryTheory.ConcreteCategory.hom
          (TopCat.Sheaf.constantSheafStalkIso (X := TopCat.of Y) (AddCommGrpCat.of ℤ) y).hom) k =
        (CategoryTheory.ConcreteCategory.hom
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat y).map
            (toSheafify (Opens.grothendieckTopology (TopCat.of Y))
              ((Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj (AddCommGrpCat.of ℤ)))))
          ((CategoryTheory.ConcreteCategory.hom
            (TopCat.Presheaf.Γgerm ((Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj
              (AddCommGrpCat.of ℤ)) y)) k) := by
      rfl
    have hρinv : ρ.inv.hom =
        (((constantSheaf (Opens.grothendieckTopology (TopCat.of Y))
          AddCommGrpCat).mapIso AddEquiv.ulift.toAddCommGrpIso).inv.hom) := by
      rw [hρ]
    have hD : (toSheafify (Opens.grothendieckTopology (TopCat.of Y))
          ((Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj (AddCommGrpCat.of ℤ)))
        ≫ (((constantSheaf (Opens.grothendieckTopology (TopCat.of Y))
            AddCommGrpCat).mapIso AddEquiv.ulift.toAddCommGrpIso).inv.hom) =
        ((Functor.const (Opens (TopCat.of Y))ᵒᵖ).map
          (((AddEquiv.ulift : ULift.{0} ℤ ≃+ ℤ).toAddCommGrpIso).inv :
            AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ULift.{0} ℤ)))
        ≫ (toSheafify (Opens.grothendieckTopology (TopCat.of Y))
          ((Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj
            (AddCommGrpCat.of (ULift.{0} ℤ)))) := by
      simp only [CategoryTheory.toSheafify, CategoryTheory.constantSheaf]
      exact (CategoryTheory.sheafificationAdjunction _ _).unit_naturality _
    have hE := by
      have h1 := TopCat.Presheaf.stalkFunctor_map_germ_apply (⊤ : Opens (TopCat.of Y)) y (htop y)
        ((Functor.const (Opens (TopCat.of Y))ᵒᵖ).map
          (((AddEquiv.ulift : ULift.{0} ℤ ≃+ ℤ).toAddCommGrpIso).inv :
            AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ULift.{0} ℤ))) k
      have h2 : ((Functor.const (Opens (TopCat.of Y))ᵒᵖ).map
            (((AddEquiv.ulift : ULift.{0} ℤ ≃+ ℤ).toAddCommGrpIso).inv :
              AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ULift.{0} ℤ))).app
            (op (⊤ : Opens (TopCat.of Y))) k = ULift.up k := rfl
      rw [h2] at h1
      exact h1
    have hgerm : TopCat.Presheaf.germ (exponentialSequence n Y).X₁.obj V y hy
          (ρ.inv.hom.app (op V) t) =
        TopCat.Presheaf.germ (exponentialSequence n Y).X₁.obj (⊤ : Opens (TopCat.of Y)) y (htop y)
          ((toSheafify (Opens.grothendieckTopology (TopCat.of Y))
              ((Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj
                (AddCommGrpCat.of (ULift.{0} ℤ)))).app (op (⊤ : Opens (TopCat.of Y)))
            (ULift.up k)) := by
      have h1 := TopCat.Presheaf.stalkFunctor_map_germ_apply V y hy ρ.inv.hom t
      rw [← h1, h2, hρinv, h3]
      have hD' := (CategoryTheory.Functor.map_comp _ _ _).symm.trans
        (congrArg (TopCat.Presheaf.stalkFunctor AddCommGrpCat y).map hD)
      have hΓ : (CategoryTheory.ConcreteCategory.hom
            (TopCat.Presheaf.Γgerm ((Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj
              (AddCommGrpCat.of ℤ)) y)) k =
          TopCat.Presheaf.germ ((Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj
            (AddCommGrpCat.of ℤ)) (⊤ : Opens (TopCat.of Y)) y (htop y) k := rfl
      exact (CategoryTheory.ConcreteCategory.comp_apply _ _ _).symm.trans
        ((CategoryTheory.ConcreteCategory.congr_hom hD' _).trans
        ((CategoryTheory.ConcreteCategory.congr_hom (CategoryTheory.Functor.map_comp _ _ _) _).trans
        ((CategoryTheory.ConcreteCategory.comp_apply _ _ _).trans
        ((congrArg (fun w => (CategoryTheory.ConcreteCategory.hom
            ((TopCat.Presheaf.stalkFunctor AddCommGrpCat y).map
              (toSheafify (Opens.grothendieckTopology (TopCat.of Y))
                ((Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj
                  (AddCommGrpCat.of (ULift.{0} ℤ))))))
          ((CategoryTheory.ConcreteCategory.hom
            ((TopCat.Presheaf.stalkFunctor AddCommGrpCat y).map
              ((Functor.const (Opens (TopCat.of Y))ᵒᵖ).map
                (((AddEquiv.ulift : ULift.{0} ℤ ≃+ ℤ).toAddCommGrpIso).inv :
                  AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ULift.{0} ℤ))))) w)) hΓ).trans
        ((congrArg (fun w => (CategoryTheory.ConcreteCategory.hom
            ((TopCat.Presheaf.stalkFunctor AddCommGrpCat y).map
              (toSheafify (Opens.grothendieckTopology (TopCat.of Y))
                ((Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj
                  (AddCommGrpCat.of (ULift.{0} ℤ)))))) w) hE).trans
          (TopCat.Presheaf.stalkFunctor_map_germ_apply (⊤ : Opens (TopCat.of Y)) y (htop y)
            (toSheafify (Opens.grothendieckTopology (TopCat.of Y))
              ((Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj
                (AddCommGrpCat.of (ULift.{0} ℤ)))) (ULift.up k)))))))
    obtain ⟨W, hyW, iV, iTop, hWV⟩ :=
      TopCat.Presheaf.germ_eq (exponentialSequence n Y).X₁.obj y hy (htop y) _ _ hgerm
    have hconstW : (exponentialSequence n Y).X₁.obj.map iTop.op
          ((toSheafify (Opens.grothendieckTopology (TopCat.of Y))
              ((Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj
                (AddCommGrpCat.of (ULift.{0} ℤ)))).app (op (⊤ : Opens (TopCat.of Y)))
            (ULift.up k)) =
        ((toSheafify (Opens.grothendieckTopology (TopCat.of Y))
            ((Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj
              (AddCommGrpCat.of (ULift.{0} ℤ)))).app (op W) (ULift.up k) :
          (exponentialSequence n Y).X₁.obj.obj (op W)) := by
      have hn := (toSheafify (Opens.grothendieckTopology (TopCat.of Y))
        ((Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj
          (AddCommGrpCat.of (ULift.{0} ℤ)))).naturality iTop.op
      calc (exponentialSequence n Y).X₁.obj.map iTop.op
            ((toSheafify (Opens.grothendieckTopology (TopCat.of Y))
                ((Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj
                  (AddCommGrpCat.of (ULift.{0} ℤ)))).app (op (⊤ : Opens (TopCat.of Y)))
              (ULift.up k))
          = (((toSheafify (Opens.grothendieckTopology (TopCat.of Y))
                ((Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj
                  (AddCommGrpCat.of (ULift.{0} ℤ)))).app (op (⊤ : Opens (TopCat.of Y)))
              ≫ (exponentialSequence n Y).X₁.obj.map iTop.op).hom (ULift.up k)) :=
          (CategoryTheory.ConcreteCategory.comp_apply _ _ _).symm
        _ = ((((Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj
                (AddCommGrpCat.of (ULift.{0} ℤ))).map iTop.op
              ≫ (toSheafify (Opens.grothendieckTopology (TopCat.of Y))
                ((Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj
                  (AddCommGrpCat.of (ULift.{0} ℤ)))).app (op W)).hom (ULift.up k)) :=
          CategoryTheory.ConcreteCategory.congr_hom hn.symm _
        _ = ((toSheafify (Opens.grothendieckTopology (TopCat.of Y))
              ((Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj
                (AddCommGrpCat.of (ULift.{0} ℤ)))).app (op W) (ULift.up k) :
            (exponentialSequence n Y).X₁.obj.obj (op W)) := by
          rw [CategoryTheory.ConcreteCategory.comp_apply]
          exact congrArg _ (show ((Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj
              (AddCommGrpCat.of (ULift.{0} ℤ))).map iTop.op (ULift.up k) =
            ULift.up k from rfl)
    have hfst : (exponentialSequence n Y).X₂.obj.map iV.op
          ((exponentialSequence n Y).f.hom.app (op V) (ρ.inv.hom.app (op V) t)) =
        algebraMap ℂ ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj (op W))
          (k : ℂ) := by
      have hnat := (exponentialSequence n Y).f.hom.naturality iV.op
      calc (exponentialSequence n Y).X₂.obj.map iV.op
            ((exponentialSequence n Y).f.hom.app (op V) (ρ.inv.hom.app (op V) t))
          = (((exponentialSequence n Y).f.hom.app (op V)
              ≫ (exponentialSequence n Y).X₂.obj.map iV.op).hom
            (ρ.inv.hom.app (op V) t)) :=
            (CategoryTheory.ConcreteCategory.comp_apply _ _ _).symm
        _ = (((exponentialSequence n Y).X₁.obj.map iV.op
              ≫ (exponentialSequence n Y).f.hom.app (op W)).hom
            (ρ.inv.hom.app (op V) t)) :=
            CategoryTheory.ConcreteCategory.congr_hom hnat.symm _
        _ = (exponentialSequence n Y).f.hom.app (op W)
            ((toSheafify (Opens.grothendieckTopology (TopCat.of Y))
                ((Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj
                  (AddCommGrpCat.of (ULift.{0} ℤ)))).app (op W) (ULift.up k)) := by
            rw [CategoryTheory.ConcreteCategory.comp_apply, hWV, hconstW]
        _ = algebraMap ℂ ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj (op W))
            (k : ℂ) :=
            exponentialSequence_f_on_constant n Y W (ULift.up k)
    have hev := congrArg (fun σ => TauCeti.holomorphicStructureSheaf.toFun
      𝓘(ℂ, Fin n → ℂ) Y (op W) σ ⟨y, hyW⟩) hfst
    change TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin n → ℂ) Y (op W)
        ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.map iV.op
          ((exponentialSequence n Y).f.hom.app (op V) (ρ.inv.hom.app (op V) t))) ⟨y, hyW⟩ =
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin n → ℂ) Y (op W)
        (algebraMap ℂ ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj (op W))
          (k : ℂ)) ⟨y, hyW⟩ at hev
    rw [TauCeti.holomorphicStructureSheaf.map_apply,
      TauCeti.holomorphicStructureSheaf.algebraMap_apply] at hev
    exact hev
  have hcomp : ∀ s : Fin 3 → κ,
      (Pi.π (fun a : Fin 3 → κ =>
          (exponentialSequence n Y).X₂.obj.obj (op (∏ᶜ (U ∘ a)))) s).hom
          ((((cechComplexFunctor U).obj (exponentialSequence n Y).X₂.obj).d 1 2).hom h) =
        (Pi.π (fun a : Fin 3 → κ =>
            (exponentialSequence n Y).X₂.obj.obj (op (∏ᶜ (U ∘ a)))) s).hom
          ((((cechComplexFunctor U).map (exponentialSequence n Y).f.hom).f 2).hom
            ((((cechComplexFunctor U).map ρ.inv.hom).f 2).hom
              (((cechComplexFunctor U).obj
                (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj).iCycles 2 z))) := by
    intro s
    have hRHS : (Pi.π (fun a : Fin 3 → κ =>
            (exponentialSequence n Y).X₂.obj.obj (op (∏ᶜ (U ∘ a)))) s).hom
          ((((cechComplexFunctor U).map (exponentialSequence n Y).f.hom).f 2).hom
            ((((cechComplexFunctor U).map ρ.inv.hom).f 2).hom
              (((cechComplexFunctor U).obj
                (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj).iCycles 2 z)))
        = (exponentialSequence n Y).f.hom.app (op (∏ᶜ (U ∘ s)))
            (ρ.inv.hom.app (op (∏ᶜ (U ∘ s)))
              ((Pi.π (fun a : Fin 3 → κ =>
                  (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj.obj
                    (op (∏ᶜ (U ∘ a)))) s).hom
                (((cechComplexFunctor U).obj
                  (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj).iCycles 2 z))) := by
      have hm1 := TauCeti.CategoryTheory.cechComplexFunctor_map_f_π U _
        (exponentialSequence n Y).f.hom 2 s
      have hm2 := TauCeti.CategoryTheory.cechComplexFunctor_map_f_π U _ ρ.inv.hom 2 s
      exact ((CategoryTheory.ConcreteCategory.comp_apply _ _ _).symm.trans
        ((CategoryTheory.ConcreteCategory.congr_hom hm1 _).trans
          (CategoryTheory.ConcreteCategory.comp_apply _ _ _))).trans
        (congrArg ((exponentialSequence n Y).f.hom.app (op (∏ᶜ (U ∘ s))))
          ((CategoryTheory.ConcreteCategory.comp_apply _ _ _).symm.trans
            ((CategoryTheory.ConcreteCategory.congr_hom hm2 _).trans
              (CategoryTheory.ConcreteCategory.comp_apply _ _ _))))
    rw [hRHS]
    apply TauCeti.holomorphicStructureSheaf.ext
    intro pt
    have hR := hstep (∏ᶜ (U ∘ s)) pt.1 pt.2 _
      ((Pi.π (fun a : Fin 3 → κ =>
          (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj.obj
            (op (∏ᶜ (U ∘ a)))) s).hom
        (((cechComplexFunctor U).obj
          (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj).iCycles 2 z)) rfl
    exact (hhδ s pt.1 pt.2).trans hR.symm
  have hfun : (Stacks.AddCommGrpCat.piIsoPi
        (fun a : Fin 3 → κ => (exponentialSequence n Y).X₂.obj.obj (op (∏ᶜ (U ∘ a))))).hom.hom
        ((((cechComplexFunctor U).obj (exponentialSequence n Y).X₂.obj).d 1 2).hom h) =
      (Stacks.AddCommGrpCat.piIsoPi
        (fun a : Fin 3 → κ => (exponentialSequence n Y).X₂.obj.obj (op (∏ᶜ (U ∘ a))))).hom.hom
        ((((cechComplexFunctor U).map (exponentialSequence n Y).f.hom).f 2).hom
          ((((cechComplexFunctor U).map ρ.inv.hom).f 2).hom
            (((cechComplexFunctor U).obj
              (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj).iCycles 2 z))) := by
    funext a
    rw [Stacks.AddCommGrpCat.piIsoPi_hom_apply, Stacks.AddCommGrpCat.piIsoPi_hom_apply]
    exact hcomp a
  have h2 := congrArg (Stacks.AddCommGrpCat.piIsoPi
    (fun a : Fin 3 → κ => (exponentialSequence n Y).X₂.obj.obj (op (∏ᶜ (U ∘ a))))).inv.hom hfun
  exact (CategoryTheory.Iso.hom_inv_id_apply
      (Stacks.AddCommGrpCat.piIsoPi
        (fun a : Fin 3 → κ => (exponentialSequence n Y).X₂.obj.obj (op (∏ᶜ (U ∘ a))))) _).symm.trans
    (h2.trans (CategoryTheory.Iso.hom_inv_id_apply
      (Stacks.AddCommGrpCat.piIsoPi
        (fun a : Fin 3 → κ => (exponentialSequence n Y).X₂.obj.obj (op (∏ᶜ (U ∘ a))))) _))

end HodgeAtoms
