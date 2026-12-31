module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.local_hom_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.evaluation_contraction
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
public section
namespace HodgeAtoms.Stack
open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open Functor.LaxMonoidal

universe u

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R : Sheaf J CommRingCat.{u}}
open Functor.OplaxMonoidal

/-- Evaluation on a section agrees with contraction after transporting the tangent
and coefficient factors, including restriction to a smaller object. -/
theorem traceKernel_evaluation_sections
    {P Q : Type*} [Category* P] [Category* Q] [MonoidalCategory P] [MonoidalCategory Q]
    (F : P ⥤ Q) (L : Q ⥤ SheafOfModules.{u} (ringCatSheaf R)) (G : P ⥤ SheafOfModules.{u} (ringCatSheaf R)) [F.Monoidal] [L.Monoidal] [G.Monoidal]
    (σ : F ⋙ L ≅ G) [NatTrans.IsMonoidal σ.hom]
    {X W : P} [ExactPairing W X] {N : Q} {A B : SheafOfModules.{u} (ringCatSheaf R)}
    (a : A ≅ G.obj X) (b : L.obj N ⟶ B) (ev : X ⊗ W ⟶ 𝟙_ P)
    (he : ε_ W X = ev) :
    let e := μ F X W ≫ F.map ev ≫ η F
    let t := (α_ (F.obj X) (F.obj W) N).inv ≫ e ▷ N ≫ (λ_ N).hom
    let c := δ L (F.obj W) N ≫ (σ.hom.app W ⊗ₘ b)
    let D := G.obj W
    letI := G.mapExactPairing W X
    letI : ExactPairing D A := exactPairingCongrRight a
    let H := SheafOfModules.forget (ringCatSheaf R)
    ∀ {U V : C} (h : U ⟶ V) (x : (L.obj (F.obj W ⊗ N)).val.obj (op V)) (n : A.val.obj (op U)),
    ((α_ A D B).inv ≫ ε_ D A ▷ B ≫ (λ_ B).hom).val.app (op U)
      ((μ H A (D ⊗ B)).app (op U)
        (n ⊗ₜ[R.obj.obj (op U)] (D ⊗ B).val.map h.op (c.val.app (op V) x))) =
    b.val.app (op U) ((μ L (F.obj X) (F.obj W ⊗ N) ≫ L.map t).val.app (op U)
      ((μ H (L.obj (F.obj X)) (L.obj (F.obj W ⊗ N))).app (op U)
        ((a.hom ≫ σ.inv.app X).val.app (op U) n ⊗ₜ[R.obj.obj (op U)]
          (L.obj (F.obj W ⊗ N)).val.map h.op x))) := by
  intro e t c D H U V h x n
  let := G.mapExactPairing W X
  let : ExactPairing D A := exactPairingCongrRight a
  let y := (L.obj (F.obj W ⊗ N)).val.map h.op x
  let d := a.hom ≫ σ.inv.app X
  let k := (α_ A D B).inv ≫ ε_ D A ▷ B ≫ (λ_ B).hom
  have hk : d ▷ L.obj (F.obj W ⊗ N) ≫ μ L (F.obj X) (F.obj W ⊗ N) ≫ L.map t ≫ b =
      (𝟙 A ⊗ₘ c) ≫ k := by
    refine (traceKernel_evaluation_contraction F L G σ.hom ev d b).trans ?_
    dsimp only [d, k, D]
    rw [Category.assoc a.hom, σ.inv_hom_id_app, Category.comp_id,
      TauCeti.exactPairingCongrRight_evaluation, Functor.mapExactPairing_evaluation, he,
      comp_whiskerRight (a.hom ▷ G.obj W), Category.assoc, ← associator_inv_naturality_left_assoc,
      ← tensorHom_id a.hom, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
  have hn := congrArg (fun f : A ⊗ L.obj (F.obj W ⊗ N) ⟶ B => f.val.app (op U)
    ((μ H A (L.obj (F.obj W ⊗ N))).app (op U) (n ⊗ₜ[R.obj.obj (op U)] y))) hk
  have nat (P Q P' Q' : SheafOfModules.{u} (ringCatSheaf R)) (f : P ⟶ P') (g : Q ⟶ Q') (p : P.val.obj (op U)) (q : Q.val.obj (op U)) :
      (f ⊗ₘ g).val.app (op U) ((μ H P Q).app (op U) (p ⊗ₜ[R.obj.obj (op U)] q)) =
        (μ H P' Q').app (op U) (f.val.app (op U) p ⊗ₜ[R.obj.obj (op U)] g.val.app (op U) q) :=
    congrArg (fun r => r.app (op U) (p ⊗ₜ[R.obj.obj (op U)] q)) (μ_natural H f g).symm
  have hr : (D ⊗ B).val.map h.op (c.val.app (op V) x) = c.val.app (op U) y :=
    congrArg (fun f => f x) (c.val.naturality h.op).symm
  rw [hr]
  rw [← tensorHom_id d] at hn
  change b.val.app (op U) ((L.map t).val.app (op U) ( (μ L (F.obj X) (F.obj W ⊗ N)).val.app (op U)
    ((d ⊗ₘ 𝟙 (L.obj (F.obj W ⊗ N))).val.app (op U) ((μ H A (L.obj (F.obj W ⊗ N))).app (op U) (n ⊗ₜ[R.obj.obj (op U)] y))))) =
    k.val.app (op U) ((𝟙 A ⊗ₘ c).val.app (op U) ((μ H A (L.obj (F.obj W ⊗ N))).app (op U) (n ⊗ₜ[R.obj.obj (op U)] y))) at hn
  rw [nat, nat] at hn
  exact hn.symm

end HodgeAtoms.Stack
