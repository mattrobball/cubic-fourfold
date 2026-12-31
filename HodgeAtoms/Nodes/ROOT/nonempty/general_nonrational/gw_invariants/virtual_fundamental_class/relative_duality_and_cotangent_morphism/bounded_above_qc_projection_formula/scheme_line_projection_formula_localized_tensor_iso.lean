module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Localization.Prod
public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.CategoryTheory.Monoidal.Functor

public noncomputable section

open CategoryTheory MonoidalCategory Functor
open scoped CategoryTheory.Prod

namespace HodgeAtoms.SchemeEtaleZariski

variable {P D E : Type*} [Category* P] [MonoidalCategory P] [Category* D] [MonoidalCategory D]
  [Category* E] (Λ : P ⥤ D) [Λ.Monoidal] (W : MorphismProperty P) [Λ.IsLocalization W]
  [W.ContainsIdentities] (τ : E × E ⥤ E) (i : D ⥤ E) (Q : P ⥤ E) (a : Λ ⋙ i ≅ Q)
  (t : ∀ K M : P, τ.obj (Q.obj K, Q.obj M) ≅ Q.obj (K ⊗ M))
  (ht : ∀ {K K' M M' : P} (f : K ⟶ K') (g : M ⟶ M'),
    τ.map (Q.map f ×ₘ Q.map g) ≫ (t K' M').hom = (t K M).hom ≫ Q.map (f ⊗ₘ g))

/-- Tensor comparisons on objects coming from a monoidal localization extend to all objects. -/
def localizedTensorIso : (i.prod i) ⋙ τ ≅ tensor D ⋙ i :=
  Localization.liftNatIso (Λ.prod Λ) (W.prod W)
    ((Λ.prod Λ) ⋙ (i.prod i) ⋙ τ) ((Λ.prod Λ) ⋙ tensor D ⋙ i) _ _
    (isoWhiskerRight (NatIso.prod a a) τ ≪≫
      (NatIso.ofComponents (F := (Q.prod Q) ⋙ τ) (G := tensor P ⋙ Q) (fun z => t z.1 z.2)
        (fun f => ht f.1 f.2)) ≪≫
      (isoWhiskerLeft (tensor P) a).symm ≪≫
      (isoWhiskerRight (Functor.Monoidal.μNatIso Λ) i).symm)

lemma localizedTensorIso_hom_app (K M : P) :
    (localizedTensorIso Λ W τ i Q a t ht).hom.app (Λ.obj K, Λ.obj M) =
      τ.map (a.hom.app K ×ₘ a.hom.app M) ≫ (t K M).hom ≫ a.inv.app (K ⊗ M) ≫
        i.map (Functor.OplaxMonoidal.δ Λ K M) := by
  refine (Localization.liftNatTrans_app (Λ.prod Λ) (W.prod W) _ _ _ _ _ (K, M)).trans ?_
  refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
  simp only [Iso.trans_hom, NatTrans.comp_app, Category.assoc]
  rfl

end HodgeAtoms.SchemeEtaleZariski
