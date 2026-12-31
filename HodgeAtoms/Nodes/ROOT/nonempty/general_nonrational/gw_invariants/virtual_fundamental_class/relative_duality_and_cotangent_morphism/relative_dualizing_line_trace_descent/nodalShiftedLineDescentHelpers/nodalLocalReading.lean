module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v u₁ v₁
local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => Sheaf.modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


theorem nodalLocalReading {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {τ : NodalLineTransitions f} (A : NodalLineAtlas hX τ)
    (U : NodalSchemeChart f) {T : Scheme.{u}} (k : T ⟶ U.curve)
    (V : NodalSchemeChart f) (ha : IsAffine V.base)
    (he : IsRepresentableWith (HoldsViaSome @Etale) V.toBase)
    (l : T ⟶ V.curve) (e : Cell(schemeStack T, X; (schemeStackMap k).vcomp U.toCurve,
      (schemeStackMap l).vcomp V.toCurve)) :
    ∃ ψ : (P(E[schemeStackMap k, DM[U.curve], DM[T]])).obj
        ((P(E[U.toCurve,hX,DM[U.curve]])).obj A.line) ≅
      (P(E[schemeStackMap k, DM[U.curve], DM[T]])).obj U.etaleLine,
      (etaleModuleCompIso U.toCurve (schemeStackMap k) hX DM[U.curve] DM[T]).hom.app A.line ≫
        ψ.hom ≫ (τ.trans U V T k l e).hom =
      (etaleModuleTwoIso e hX DM[T]).hom.app A.line ≫ nodalLineAtTest hX A.line V (A.iso V ha he) l := by
  let c := (etaleModuleCompIso U.toCurve (schemeStackMap k) hX DM[U.curve] DM[T]).app A.line
  let a := (etaleModuleTwoIso e hX DM[T]).app A.line
  let d := (etaleModuleCompIso V.toCurve (schemeStackMap l) hX DM[V.curve] DM[T]).app A.line
  let b := (P(E[schemeStackMap l,DM[V.curve],DM[T]])).mapIso (A.iso V ha he)
  let t := τ.trans U V T k l e
  refine ⟨c.symm ≪≫ a ≪≫ d ≪≫ b ≪≫ t.symm, ?_⟩
  rw [nodalLineAtTest_def]
  change c.hom ≫ (c.symm ≪≫ a ≪≫ d ≪≫ b ≪≫ t.symm).hom ≫ t.hom =
    a.hom ≫ d.hom ≫ b.hom
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

end HodgeAtoms
