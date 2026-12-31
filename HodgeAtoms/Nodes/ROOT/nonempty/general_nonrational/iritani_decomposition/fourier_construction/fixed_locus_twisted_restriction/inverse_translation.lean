module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.translation_descent
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.linearization_triangle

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

set_option quotPrecheck false in
local notation "Base(" S ")" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)

/-- The inverse of the linearization evaluated along a point section
induces the relative cotangent differential of translation by that point. -/
theorem bigJFixed_inverse_translation {S : Scheme.{0}} {G : Over S} [GrpObj G]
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
    (w : StackInGroupoids.Hom X.X (groupSchemeActionProduct G X).X)
    (v : StackInGroupoids.Hom (schemeStack S) (groupSchemeActionProduct G Base(S)).X)
    (u : StackInGroupoids.Hom X.X X.X)
    (d : Cell(X.X,(groupSchemeActionProduct G Base(S)).X;w.vcomp m.onProduct,X.toBase.vcomp v))
    (ep : Cell(X.X,X.X;w.vcomp (groupSchemeActionProjectionPseudofunctor G X),
      Pseudofunctor.StrongTrans.id X.X.toSchPseudofunctor))
    (ea : Cell(X.X,X.X;w.vcomp action.smul,u))
    (bp : Cell(schemeStack S,schemeStack S;v.vcomp (groupSchemeActionProjectionPseudofunctor G Base(S)),
      Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor))
    (ba : Cell(schemeStack S,schemeStack S;v.vcomp b.smul,
      Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor))
    (e : Cell(X.X,schemeStack S;u.vcomp X.toBase,
      X.toBase.vcomp (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor))) :
    let K := J.cotangentObject hX hS
    let p := groupSchemeActionProjectionPseudofunctor G X
    let θ := dmCotangentTorusLinearization (X := X) (Y := Base(S)) m hX hS hProd hT J R hf
    let δ := (RelativeDmCotangentDescent hX hX hS hS X.toBase X.toBase u (𝟙 _) e J J).val
    (dmEtaleDerivedTriangleComparison (X := (groupSchemeActionProduct G X).X) (S := X.X) (T := X.X) action.smul w u ea hProd hX hX).hom.app K ≫ δ =
      (dmStackDerivedPullback (X := (groupSchemeActionProduct G X).X) (X' := X.X) w hProd hX).map θ.inv ≫
        (dmEtaleDerivedTriangleComparison (X := (groupSchemeActionProduct G X).X) (S := X.X) (T := X.X) p w (Pseudofunctor.StrongTrans.id X.X.toSchPseudofunctor) ep hProd hX hX).hom.app K ≫
        (dmDerivedPullbackIdentityIso X.X hX).hom.app K := by
  intro K p θ δ
  let i := Bicategory.leftUnitor (B := SchPseudofunctor.{0}) X.toBase ≪≫
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) X.toBase).symm
  have hi := (relativeDmCotangent_pasting hX hProd hX hS hT hS action.smul b.smul w v
    (eqToIso m.smul_hom) d J R J).1
  have hp := bigJFixed_translation_descent hX hProd hS hT
    (eqToIso m.onProduct_snd.symm) d ep bp i J R
  have ha := bigJFixed_translation_descent hX hProd hS hT
    (eqToIso m.smul_hom) d ea ba e J R
  have ht := dmCotangentTorusLinearization_hom_comp (X := X) (Y := Base(S)) m hX hS hProd hT J R hf
  have aux {C D : Type 2} [Category.{1} C] [Category.{1} D] (F : C ⥤ D)
      {A B V : C} (t : A ≅ B) {p : A ⟶ V} {a : B ⟶ V}
      (h : t.hom ≫ a = p) {W : D} (r : F.obj V ⟶ W) :
      F.map a ≫ r = F.map t.inv ≫ F.map p ≫ r := by
    rw [← h, Functor.map_comp, Category.assoc, ← Category.assoc (F.map t.inv),
      ← Functor.map_comp, t.inv_hom_id, F.map_id, Category.id_comp]
  rw [← hi]
  refine ha.symm.trans ((aux (dmStackDerivedPullback w hProd hX) θ ht _).trans ?_)
  exact congrArg (fun g => (dmStackDerivedPullback w hProd hX).map θ.inv ≫ g) hp

end HodgeAtoms.Stack
