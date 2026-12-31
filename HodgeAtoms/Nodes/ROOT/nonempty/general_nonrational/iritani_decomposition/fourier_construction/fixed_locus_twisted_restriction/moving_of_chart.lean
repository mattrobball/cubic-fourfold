module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_data.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_of_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_of_point.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "Torus" => T(ℂ,1)
local notation "SpecC" => Spec (CommRingCat.of ℂ)
local notation "Pt" => (⟨schemeStack SpecC, 𝟙 (schemeStack SpecC).toSchPseudofunctor⟩ : StackOver SpecC)
local notation "sc" M:max p:max b:max => Scheme.Modules.globalSectionsSmul M
  ((p).appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ ((b) 0))))

seal DerivedCategory.Q in
/-- The action on a chart of a fixed component parametrized by a smooth projective variety gives the
weight geometry of every restriction of the equivariant obstruction theory. -/
theorem bigJFixed_moving_of_chart
    (F : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hF : IsSeparatedDMFiniteType (OnBase F))
    (X : FppfSliceStack (Spec (CommRingCat.of ℂ)))
    (hX : IsDeligneMumford (OnBase X).X)
    (A_coh : CoherentGroupPresheafAction (yonedaGrp.obj (T(ℂ,1))) X.val)
    (actStrict : StrictSliceGroupAction (T(ℂ,1)) X.val)
    (act : DmStackGroupAction (G := (T(ℂ,1)).X) (OnBase X).X (OnBase X).toBase)
    (hTX : IsDeligneMumford (groupSchemeActionProduct (T(ℂ,1)).X (OnBase X)).X)
    (α : (trivialCoherentAction (yonedaGrp.obj (T(ℂ,1))) F.val).action ⟶ A_coh.action)
    (base : DmStackGroupAction (G := (Torus).X) (Pt).X (Pt).toBase)
    (m : EquivariantDmStackMorphism (OnBase X).X (Pt).X (OnBase X).toBase (Pt).toBase
      (OnBase X).toBase act base)
    (hGS : IsAlgebraicStack (groupSchemeActionProduct (Torus).X Pt).X) (hflat : Flat (Torus).X.hom)
    (E : EquivariantPerfectObstructionTheory (X := OnBase X) (Y := Pt)
      m hX (schemeStack_isDeligneMumford SpecC).isAlgebraicStack hTX hGS hflat)
    (D : SmoothProjectiveComplexVariety) {Y : Over (Spec (CommRingCat.of ℂ))} (i : D.over ⟶ Y)
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf D.scheme)
    (χ : ULift.{0} (Fin 1) →₀ ℤ)
    (f : StackInGroupoids.Hom (OnBase F).X (schemeStack Y.left))
    (w : StackOver.Hom ⟨schemeStack D.scheme, schemeStackMap D.structureMap⟩ (OnBase F))
    (hw : w.left.IsFiberwiseEquiv)
    (hi : ∀ (U : Scheme.{0}) (k : U ⟶ D.scheme),
        (((w.left.vcomp f).app ⟨op U⟩).toFunctor.obj ⟨⟨k⟩⟩).down.as = k ≫ i.left)
    (a : Wt → Fin 1 →₀ ℤ) (ha : Function.Injective a) (hn : ∀ j, a j ≠ 0)
    (hc : ∀ j, Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1))
            (-(a j)) = (j : ℤ) • χ)
    (h : bigJFixedChartAction F hF (OnBase X) hX act hTX
      (coherentActionUnderlyingMap Torus F (trivialCoherentAction (yonedaGrp.obj Torus) F.val)
        X A_coh α) D w
      (Limits.biproduct (fun j => V j)).dual.obj
      ((MonoidalClosed.pre (Limits.biproduct.map (fun j => (ObjectProperty.homMk
        (sc (V j).obj D.structureMap (a j)) : V j ⟶ V j))).hom).app (𝟙_ D.scheme.Modules))) :
    bigJFixedMovingData 1 F hF X hX A_coh actStrict act hTX α
      (K := DerivedCategory.Q.obj E.underlying.resolution) E.sourceDescent.descentIso
      (bigJFixedWeightGeometry F hF D i V χ f) :=
  bigJFixed_geometry_of_ordinary F hF X hX A_coh actStrict act hTX α base m hGS hflat E D i V χ f
    (bigJFixed_ordinary_of_point F hF (OnBase X) hX act hTX _ D i V χ f w hw hi a ha hn hc
      (bigJFixed_point_of_sum F hF (OnBase X) hX act hTX _ D V w a h))

end HodgeAtoms
