module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_low
import HodgeAtoms.Nodes.def.chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.cotangent
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
public section
namespace HodgeAtoms
open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

set_option backward.isDefEq.respectTransparency false in
/-- Apply product comparison to the absolute presentations over the point. -/
theorem bigJFixed_product_point {K : Type} [Field K]
    {W X Y A B D : StackOver (Spec (CommRingCat.of K))}
    (hW : IsDeligneMumford W.X) (hX : IsDeligneMumford X.X) (hY : IsDeligneMumford Y.X)

    (x : StackOver.Hom W X) (y : StackOver.Hom W Y)
    (xy : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    (p : StackOver.Hom X A) (q : StackOver.Hom Y B) (k : StackOver.Hom W D)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of K))))
    (F : RelativeDmCotangentPresentation (p.left ≫ A.toBase))
    (G : RelativeDmCotangentPresentation (q.left ≫ B.toBase))
    (H : RelativeDmCotangentPresentation (k.left ≫ D.toBase)) :
    ∃ (e : (x.left ≫ (p.left ≫ A.toBase) : St W.X ⟶ St (schemeStack (Spec (CommRingCat.of K)))) ≅
          (k.left ≫ D.toBase) ≫ 𝟙 _)
      (f : (y.left ≫ (q.left ≫ B.toBase) : St W.X ⟶ St (schemeStack (Spec (CommRingCat.of K)))) ≅
          (k.left ≫ D.toBase) ≫ 𝟙 _),
    let α := (RelativeDmCotangentDescent hX hW hS hS _ _ x.left _ e F H).val
    let β := (RelativeDmCotangentDescent hY hW hS hS _ _ y.left _ f G H).val
    IsIso ((homologyFunctor _ 0).map (biprod.desc α β)) ∧
      Epi ((homologyFunctor _ (-1)).map (biprod.desc α β)) := by
  let Z : StackOver (Spec (CommRingCat.of K)) := StackOver.mk (schemeStack (Spec (CommRingCat.of K))) (𝟙 (St (schemeStack (Spec (CommRingCat.of K)))))
  let i : StackOver.Hom Z Z := 𝟙 Z.toOver
  let P : StackOver.Hom X Z := Over.homMk (p.left ≫ A.toBase) (by
    change (p.left ≫ A.toBase) ≫ 𝟙 _ = X.toBase
    exact (Category.comp_id _).trans (Over.w p))
  let Q : StackOver.Hom Y Z := Over.homMk (q.left ≫ B.toBase) (by
    change (q.left ≫ B.toBase) ≫ 𝟙 _ = Y.toBase
    exact (Category.comp_id _).trans (Over.w q))
  let L : StackOver.Hom W Z := Over.homMk (k.left ≫ D.toBase) (by
    change (k.left ≫ D.toBase) ≫ 𝟙 _ = W.toBase
    exact (Category.comp_id _).trans (Over.w k))
  have uniq (a b : StackOver.Hom W Z) : a.left = b.left := by
    have h := (Over.w a).trans (Over.w b).symm
    change a.left ≫ 𝟙 _ = b.left ≫ 𝟙 _ at h
    simpa only [Category.comp_id] using h
  have e : (x.left ≫ P.left : St W.X ⟶ St Z.X) = L.left ≫ i.left := uniq (x ≫ P : W.toOver ⟶ Z.toOver) (L ≫ i : W.toOver ⟶ Z.toOver)
  have f : (y.left ≫ Q.left : St W.X ⟶ St Z.X) = L.left ≫ i.left := uniq (y ≫ Q : W.toOver ⟶ Z.toOver) (L ≫ i : W.toOver ⟶ Z.toOver)
  have sq : IsTwoCartesian i.left i.left Z.toBase Z.toBase := by
    let I := 𝟙 Z.X.toSchPseudofunctor
    let c : I ≫ I ≅ I ≫ I := Iso.refl _
    exact isTwoCartesian_of_isFiberwiseEquiv (StackInGroupoids.Hom.isFiberwiseEquiv_id Z.X)
      (StackInGroupoids.Hom.isFiberwiseEquiv_id Z.X) c.hom.as
      (fun U => ⟨c.inv.as.app U, congrArg (fun x => x.as.app U) c.hom_inv_id,
        congrArg (fun x => x.as.app U) c.inv_hom_id⟩)
  exact ⟨eqToIso e,eqToIso f,bigJFixed_product_low hW hX hY hS hS hS x y xy i i
    sq P Q L (eqToIso e) (eqToIso f) F G H⟩

end HodgeAtoms
