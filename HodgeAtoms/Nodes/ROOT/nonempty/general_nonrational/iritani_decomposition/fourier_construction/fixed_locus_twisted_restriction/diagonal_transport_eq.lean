module
public import HodgeAtoms.Nodes.def.chow.equivariant_chow_restriction_exists.transported
import HodgeAtoms.Nodes.def.chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.def.chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.def.chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.def.chow.equivariant_chow_mixed_functoriality_public.property_transfer

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
universe u
namespace HodgeAtoms.Stack

/-- Flat change of ambient stack preserves refined Gysin on a common model over the test. -/
theorem bigJFixed_diagonal_transport_eq {K : Type u} [Field K]
    {Y' Y Z Y₁' Y₁ U : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hY₁' : IsSeparatedDMFiniteType Y₁') (hY₁ : IsSeparatedDMFiniteType Y₁)
    (hZ : IsSeparatedDMFiniteType Z)
    (hU : IsSeparatedDMFiniteType U)
    (i : StackOver.Hom Y' Y) (i₁ : StackOver.Hom Y₁' Y₁)
    (g : StackOver.Hom Z Y) (g₁ : StackOver.Hom Z Y₁) (d : ℕ)
    (v : StackOver.Hom Y₁ Y) (v' : StackOver.Hom Y₁' Y')
    (hv : IsFlatMorphismDMStacks v.left) (l : ℕ)
    (hl : IsPureRelativeDimensionDMStacks v.left l)
    (hbase : IsTwoCartesian v'.left i₁.left i.left v.left)
    (hg : Nonempty (@Iso (Z.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (g₁.left.vcomp v.left) g.left))
    (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (hi₁ : IsStackRegularClosedImmersionOfCodimension d i₁.left)
    (s : StackOver.Hom U Z)
    (e : StackOver.Hom (StackOver.twoFibreProduct g₁ i₁) U)
    (f : StackOver.Hom (StackOver.twoFibreProduct g i) U)
    (he : e.left.IsFiberwiseEquiv) (hf : f.left.IsFiberwiseEquiv)
    (he' : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hY₁' hY₁ hZ i₁ g₁) hU e)
    (hf' : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hY' hY hZ i g) hU f)
    (h₁ : Nonempty (@Iso ((StackOver.twoFibreProduct g₁ i₁).X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (e.left.vcomp s.left) (StackOver.twoFibreProductFst g₁ i₁).left))
    (h₂ : Nonempty (@Iso ((StackOver.twoFibreProduct g i).X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (f.left.vcomp s.left) (StackOver.twoFibreProductFst g i).left))
    (a : ℤ) (x : rationalChowGroup Z.X a) :
    chowProperPushforward K (a - d) (twoFibreProduct_dmFiniteType hY₁' hY₁ hZ i₁ g₁) hU e he'
      (refinedGysin hY₁' hY₁ hZ i₁ g₁ d hi₁ a x) =
    chowProperPushforward K (a - d) (twoFibreProduct_dmFiniteType hY' hY hZ i g) hU f hf'
      (refinedGysin hY' hY hZ i g d hi a x) := by
  obtain ⟨hp, hn, hz⟩ := rationalChowFlatPullback_id Z hZ
  obtain ⟨hr, hrn, hu⟩ := rationalChowFlatPullback_id U hU
  let P : U.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := s.left
  let c : 𝟙 U.X.toSchPseudofunctor ≫ P ≅ P ≫ 𝟙 Z.X.toSchPseudofunctor := λ_ P ≪≫ (ρ_ P).symm
  have hc : IsTwoCartesian (Over.Hom.left (𝟙 U.toOver)) s.left s.left (Over.Hom.left (𝟙 Z.toOver)) :=
    isTwoCartesian_of_isFiberwiseEquiv (StackInGroupoids.Hom.isFiberwiseEquiv_id U.X)
      (StackInGroupoids.Hom.isFiberwiseEquiv_id Z.X) c.hom.as
      (fun T => ⟨c.inv.as.app T, congrArg (fun m => m.as.app T) c.hom_inv_id,
        congrArg (fun m => m.as.app T) c.inv_hom_id⟩)
  let G : Z.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := g.left
  have H := refinedGysin_flat_transport hY' hY hY₁' hY₁ hZ hZ hU hU i i₁ g g₁ d
    (𝟙 Z.toOver) v v' hv l hl hbase ⟨hg.some ≪≫ (λ_ G).symm⟩ hi hi₁ hp 0 hn
    (𝟙 U.toOver) hr hrn s s hc e f he hf he' hf' h₁ h₂ a x
  have move (b : ℤ) (hb : b = a) (y : rationalChowGroup Z.X b)
      (hy : rationalChowReindex hb y = x) :
      rationalChowReindex (congrArg (fun t : ℤ => t - d) hb)
        (chowProperPushforward K (b - d) (twoFibreProduct_dmFiniteType hY₁' hY₁ hZ i₁ g₁) hU e he'
          (refinedGysin hY₁' hY₁ hZ i₁ g₁ d hi₁ b y)) =
        chowProperPushforward K (a - d) (twoFibreProduct_dmFiniteType hY₁' hY₁ hZ i₁ g₁) hU e he'
          (refinedGysin hY₁' hY₁ hZ i₁ g₁ d hi₁ a x) := by
    subst b
    rw [rationalChowReindex_self] at hy ⊢
    rw [hy]
  refine (move _ (Int.add_zero a) _ (hz a x)).symm.trans ?_
  refine (congrArg (rationalChowReindex (show a + (↑(0 : ℕ) : ℤ) - d = a - d by omega)) H).trans ?_
  rw [rationalChowReindex_trans]
  exact hu _ _

end HodgeAtoms.Stack
