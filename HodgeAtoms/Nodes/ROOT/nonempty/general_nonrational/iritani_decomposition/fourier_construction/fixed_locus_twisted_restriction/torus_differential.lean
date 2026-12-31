module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.face_factor
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.faces
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option cleanup.letToHave false

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Equality after applying the two absolute face differentials implies invariance
under the cotangent linearization at an identified pair of endpoints. -/
theorem bigJFixed_torus_differential {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {X : StackOver S} (hX : IsDeligneMumford X.X)
    {action : DmStackGroupAction (S := S) (G := G) X.X X.toBase}
    {b : DmStackGroupAction (S := S) (G := G) (schemeStack S) (𝟙 (schemeStack S).toSchPseudofunctor)}
    (m : EquivariantDmStackMorphism X.X (schemeStack S) X.toBase
      (𝟙 (schemeStack S).toSchPseudofunctor) X.toBase action b)
    (hS : IsAlgebraicStack (schemeStack S))
    (hProd : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hT : IsAlgebraicStack (groupSchemeActionProduct G
      ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩).X)
    (J : RelativeDmCotangentPresentation X.toBase)
    (R : RelativeDmCotangentPresentation m.onProduct) (hf : Flat G.hom)
    {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (i : StackInGroupoids.Hom Q X.X)
    (τ : StackInGroupoids.Hom Q (groupSchemeActionProduct G X).X)
    (ep : Cell(Q,X.X; τ.vcomp (groupSchemeActionProjectionPseudofunctor G X),i))
    (ea : Cell(Q,X.X; τ.vcomp action.smul,i))
    (z : StackInGroupoids.Hom (groupSchemeActionProduct G X).X (schemeStack S))
    (P : RelativeDmCotangentPresentation z)
    (cp : Cell((groupSchemeActionProduct G X).X,schemeStack S;
      (groupSchemeActionProjectionPseudofunctor G X).vcomp X.toBase,
      z.vcomp (𝟙 (schemeStack S).toSchPseudofunctor)))
    (ca : Cell((groupSchemeActionProduct G X).X,schemeStack S;
      action.smul.vcomp X.toBase,z.vcomp (𝟙 (schemeStack S).toSchPseudofunctor))) :
    let F := dmStackDerivedPullback i hX hQ
    let L := dmStackDerivedPullback τ hProd hQ
    let p := groupSchemeActionProjectionPseudofunctor G X
    let e := dmEtaleDerivedTriangleComparison (X := (groupSchemeActionProduct G X).X) (S := X.X) (T := Q) p τ i ep hProd hX hQ
    let d := dmEtaleDerivedTriangleComparison (X := (groupSchemeActionProduct G X).X) (S := X.X) (T := Q) action.smul τ i ea hProd hX hQ
    let K := J.cotangentObject hX hS
    let Dp := (RelativeDmCotangentDescent hX hProd hS hS X.toBase z p (𝟙 _) cp J P).val
    let Da := (RelativeDmCotangentDescent hX hProd hS hS X.toBase z action.smul (𝟙 _) ca J P).val
    let θ := dmCotangentTorusLinearization (X := X)
      (Y := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩) m hX hS hProd hT J R hf
    ∀ {W : D[Q]} (f : W ⟶ F.obj K),
      f ≫ (e.symm.app K).hom ≫ L.map Dp = f ≫ (d.symm.app K).hom ≫ L.map Da →
      f ≫ ((e.symm.app K ≪≫ L.mapIso θ ≪≫ d.app K).hom - 𝟙 _) = 0 := by
  intro F L p e d K Dp Da θ W f h
  let Y : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
  let j := groupSchemeActionProjectionPseudofunctor G Y
  have hb : b.smul = j := by
    have hh : b.smul.vcomp (𝟙 (schemeStack S).toSchPseudofunctor) =
        j.vcomp (𝟙 (schemeStack S).toSchPseudofunctor) := b.smul_over
    exact hom_schemeStack_eq_of_iso ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) b.smul).symm ≪≫
      eqToIso hh ≪≫ Bicategory.rightUnitor (B := SchPseudofunctor.{0}) j)
  have hi : action.smul.vcomp X.toBase = p.vcomp X.toBase := action.smul_over
  obtain ⟨ha, hθ⟩ := cotangentTrivialFaces (X := X) (B := Y) m hX hS hProd hT J R hf hb hi
  let a : Cell((groupSchemeActionProduct G X).X,schemeStack S;
      (Pseudofunctor.StrongTrans.id _).vcomp z,m.onProduct.vcomp j) :=
    Bicategory.leftUnitor (B := SchPseudofunctor.{0}) z ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) z).symm ≪≫ cp.symm ≪≫ eqToIso m.onProduct_snd.symm
  have hp := bigJFixed_face_factor hX hProd hS hT cp a (eqToIso m.onProduct_snd.symm) J P R
  have hq := bigJFixed_face_factor hX hProd hS hT ca a (eqToIso (hi.trans m.onProduct_snd.symm)) J P R
  let r := (dmDerivedPullbackIdentityIso _ hProd).inv.app (P.cotangentObject hProd hS) ≫
      (RelativeDmCotangentDescent hProd hProd hS hT z m.onProduct (𝟙 _) j a P R).val
  have aux {C E : Type 2} [Category.{1} C] [Category.{1} E] [Preadditive E] (H : C ⥤ E)
      {A B V T : C} {U W : E} (u : U ≅ H.obj A) (v : U ≅ H.obj B) (w : A ≅ B)
      (x : A ⟶ V) (y : B ⟶ V) (r : V ⟶ T) (s : A ⟶ T) (t : B ⟶ T)
      (ht : IsIso t) (hs : w.hom ≫ t = s) (hx : x ≫ r = s) (hy : y ≫ r = t)
      (g : W ⟶ U) (hg : g ≫ u.hom ≫ H.map x = g ≫ v.hom ≫ H.map y) :
      g ≫ ((u ≪≫ H.mapIso w ≪≫ v.symm).hom - 𝟙 _) = 0 := by
    have he := congrArg (fun l => l ≫ H.map r) hg
    simp only [Category.assoc, ← H.map_comp, hx, hy] at he
    rw [Preadditive.comp_sub, sub_eq_zero, Category.comp_id]
    apply (cancel_mono (v.hom ≫ H.map t)).mp
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id_assoc, ← H.map_comp, hs]
    exact he
  exact aux L (e.symm.app K) (d.symm.app K) θ Dp Da r _ _ ha hθ hp hq f h
end HodgeAtoms.Stack
