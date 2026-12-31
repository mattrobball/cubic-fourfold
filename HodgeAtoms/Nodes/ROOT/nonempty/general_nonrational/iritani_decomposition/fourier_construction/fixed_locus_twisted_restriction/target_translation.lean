module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dl_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_faces
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dl_arm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_fix
import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
local notation "St" => StackInGroupoids.toSchPseudofunctor
set_option quotPrecheck false in
local notation "Base" S:arg => (⟨schemeStack S, 𝟙 (St (schemeStack S))⟩ : StackOver S)

attribute [local instance] smallEtaleHasDerivedCategory

set_option cleanup.letToHave false in
/-- At a group point the inverse cotangent linearization is
the differential of the specified translation. -/
theorem bigJFixed_target_translation {S : Scheme.{0}} {G : Over S} [GrpObj G]
    (M : StackOver S) {act : DmStackGroupAction (G := G) M.X M.toBase}
    {actS : DmStackGroupAction (G := G) (Base S).X (Base S).toBase}
    (m : EquivariantDmStackMorphism M.X (Base S).X M.toBase (Base S).toBase M.toBase act actS)
    (t : Over.mk (𝟙 S) ⟶ G)
    (σ : St M.X ⟶ St (groupSchemeActionProduct G M).X)
    (ep : σ ≫ groupSchemeActionProjectionPseudofunctor G M ≅ 𝟙 _)
    (ht : σ.vcomp (actFst (G := G) M.toBase) = M.toBase.vcomp (schemeStackMap t.left))
    (hM : IsDeligneMumford M.X) (hS : IsAlgebraicStack (schemeStack S))
    (hU : IsDeligneMumford (groupSchemeActionProduct G M).X)
    (hV : IsAlgebraicStack (groupSchemeActionProduct G (Base S)).X)
    (hFlat : Flat G.hom)
    (hs : actS.smul = groupSchemeActionProjectionPseudofunctor G (Base S))
    (A : RelativeDmCotangentPresentation M.toBase) (B : RelativeDmCotangentPresentation m.onProduct)

    (u : St M.X ⟶ St M.X) (ea : σ ≫ act.smul ≅ u)
    (eu : (u ≫ M.toBase : St M.X ⟶ St (schemeStack S)) ≅ M.toBase ≫ 𝟙 (St (schemeStack S))) :
    let p : St (groupSchemeActionProduct G M).X ⟶ St M.X := groupSchemeActionProjectionPseudofunctor G M
    let K := A.cotangentObject hM hS
    let δ : (dmStackDerivedPullback p hM hU).obj K ≅ (dmStackDerivedPullback act.smul hM hU).obj K :=
      dmCotangentTorusLinearization (X := M) (Y := Base S) m hM hS hU hV A B hFlat
    (dmEtaleDerivedTriangleComparison (X := (groupSchemeActionProduct G M).X) (S := M.X) (T := M.X) act.smul σ u ea hU hM hM).hom.app K ≫
      (RelativeDmCotangentDescent hM hM hS hS M.toBase M.toBase u (𝟙 _) eu A A).val =
      (dmStackDerivedPullback σ hU hM).map δ.inv ≫
        (dmEtaleDerivedTriangleComparison (X := (groupSchemeActionProduct G M).X) (S := M.X) (T := M.X) p σ (Pseudofunctor.StrongTrans.id (St M.X)) ep hU hM hM).hom.app K ≫
        (dmDerivedPullbackIdentityIso M.X hM).hom.app K := by
  intro p K δ
  obtain ⟨i,⟨β⟩,⟨s⟩⟩ := bigJFixed_dl_section (G := G) (act := act) (actS := actS) M m t σ ep ht
  obtain ⟨cp,ca,hm⟩ := bigJFixed_target_faces (G := G) (f := M.toBase) (actX := act)
    (actY := actS) (X := M) (Y := Base S) m hM hS hU hV A B hFlat hs
  have hd := bigJFixed_dl_translation hM hU hS hV cp ca s ep ea β eu
    (fun T _ => HodgeAtoms.schemeStack_hom_subsingleton T _ _)
    (fun T _ => HodgeAtoms.schemeStack_hom_subsingleton T _ _) A B δ.hom hm
  exact ((dmStackDerivedPullback σ hU hM).mapIso δ).eq_inv_comp.mpr hd

end HodgeAtoms.Stack
