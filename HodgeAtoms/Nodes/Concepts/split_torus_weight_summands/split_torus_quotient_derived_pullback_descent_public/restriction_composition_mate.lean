module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.smooth_derived_restriction_two_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
import TauCeti.CategoryTheory.Adjunction.Mates
import StacksFrontier.LinearAlgebra.ExteriorPower.SemilinearDerived

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open TauCeti.SheafOfModules (ringCatSheaf)

/-- The composition law for smooth restriction passes from direct images to pullbacks
by taking mates under the module adjunctions. -/
theorem smoothRestrictionComposition_mate {W P X Z : StackInGroupoids.{u}}
    (g : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor)
    (f : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q)
    (hfq : IsRepresentableWith (HoldsViaSome @Smooth) (f ≫ q))
    (hgfq : IsRepresentableWith (HoldsViaSome @Smooth) (g ≫ (f ≫ q)))
    (hgf_q : IsRepresentableWith (HoldsViaSome @Smooth) ((g ≫ f) ≫ q))
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P) (hW : IsDeligneMumford W) :
    let M := SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth)
    let Fq := (smoothAtlasModuleRestriction q hq hX).choose
    let Ffq := (smoothAtlasModuleRestriction (f ≫ q) hfq hP).choose
    let Fgfq := (smoothAtlasModuleRestriction (g ≫ (f ≫ q)) hgfq hW).choose
    let Fb := (smoothAtlasModuleRestriction ((g ≫ f) ≫ q) hgf_q hW).choose
    let φf := inducedEtaleRingedToposMorphism f hX hP
    let φg := inducedEtaleRingedToposMorphism g hP hW
    let φgf := inducedEtaleRingedToposMorphism (g.vcomp f) hX hW
    let RX := structureSheafCommRing X.toSchPseudofunctor
    let RP := structureSheafCommRing P.toSchPseudofunctor
    let RW := structureSheafCommRing W.toSchPseudofunctor
    let Rf := Sheaf.moduleDirectImage φf
    let Rg := Sheaf.moduleDirectImage φg
    let Rgf := Sheaf.moduleDirectImage φgf
    let Lf := Sheaf.modulePullback RX RP φf
    let adjf : CategoryTheory.Adjunction Lf Rf := Sheaf.modulePullbackDirectImageAdjunction RX RP φf
    let Lg := Sheaf.modulePullback RP RW φg
    let adjg : CategoryTheory.Adjunction Lg Rg := Sheaf.modulePullbackDirectImageAdjunction RP RW φg
    let Lgf := Sheaf.modulePullback RX RW φgf
    let adjgf : CategoryTheory.Adjunction Lgf Rgf := Sheaf.modulePullbackDirectImageAdjunction RX RW φgf
    let t : Sheaf.RingedToposMorphism.Iso φgf (φf.comp φg) := etaleRingedToposCompositionIso f g hX hP hW
    let α : Fgfq ≅ Fb := smoothRestrictionTwoIso hgf_q hgfq hW (Bicategory.associator g f q)
    let νf : Fq ⟶ Ffq ⋙ Rf := (smoothRestrictionComposition_exists f q hq hfq hX hP).choose
    let νg : Ffq ⟶ Fgfq ⋙ Rg := (smoothRestrictionComposition_exists g (f ≫ q) hfq hgfq hP hW).choose
    let νgf : Fq ⟶ Fb ⋙ Rgf := (smoothRestrictionComposition_exists (g ≫ f) q hq hgf_q hX hW).choose
    let ηf : Fq ⋙ Lf ⟶ Ffq := ((adjf.whiskerRight M).homEquiv Fq Ffq).symm νf
    let ηg : Ffq ⋙ Lg ⟶ Fgfq := ((adjg.whiskerRight M).homEquiv Ffq Fgfq).symm νg
    let ηgf : Fq ⋙ Lgf ⟶ Fb := ((adjgf.whiskerRight M).homEquiv Fq Fb).symm νgf
    νgf ≫ Functor.whiskerLeft Fb ((Sheaf.moduleDirectImageTwoIso t).inv ≫
        (Sheaf.moduleDirectImageCompIso φf φg).inv) =
      νf ≫ Functor.whiskerRight νg Rf ≫ Functor.whiskerRight α.hom (Rg ⋙ Rf) →
    Functor.whiskerLeft Fq ((Sheaf.modulePullbackTwoIso t).hom ≫
        (Sheaf.modulePullbackCompIso φf φg).hom) ≫
      Functor.whiskerRight ηf Lg ≫ ηg ≫ α.hom = ηgf := by
  have mateAux {I A B C : Type (u + 2)} [Category.{u + 1} I] [Category.{u + 1} A]
      [Category.{u + 1} B] [Category.{u + 1} C]
      {L : A ⥤ B} {R : B ⥤ A} {K : B ⥤ C} {S : C ⥤ B}
      {U V : A ⥤ C} {T D : C ⥤ A}
      (a : L ⊣ R) (b : K ⊣ S) (c : U ⊣ T) (d : V ⊣ D)
      (e : T ≅ D) (j : S ⋙ R ≅ T)
      (l : V ≅ U) (r : U ≅ L ⋙ K)
      (hl : l = (conjugateIsoEquiv c d).symm e)
      (hr : r = (a.leftAdjointCompIso b c j).symm)
      (F : I ⥤ A) (G : I ⥤ B) (H N : I ⥤ C)
      (x : F ⟶ G ⋙ R) (y : G ⟶ H ⋙ S) (z : F ⟶ N ⋙ D) (p : H ⟶ N)
      (h : z ≫ Functor.whiskerLeft N (e.inv ≫ j.inv) =
        x ≫ Functor.whiskerRight y R ≫ Functor.whiskerRight p (S ⋙ R)) :
      Functor.whiskerLeft F (l.hom ≫ r.hom) ≫
      Functor.whiskerRight (((a.whiskerRight I).homEquiv F G).symm x) K ≫
        ((b.whiskerRight I).homEquiv G H).symm y ≫ p =
        ((d.whiskerRight I).homEquiv F N).symm z := by
    rw [hl, hr, Iso.symm_hom]
    refine NatTrans.ext (funext fun i => ?_)
    have hi := NatTrans.congr_app h i
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.comp_map] at hi
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Stacks.CategoryTheory.Adjunction.whiskerRight_homEquiv_symm_app, Category.assoc]
    apply (d.homEquiv (F.obj i) (N.obj i)).injective
    rw [Equiv.apply_symm_apply, ← Adjunction.homEquiv_conjugateEquiv c d,
      conjugateIsoEquiv_symm_apply_hom, Equiv.apply_symm_apply,
      ← Adjunction.homEquiv_conjugateEquiv (a.comp b) c,
      Adjunction.conjugateEquiv_leftAdjointCompIso_inv, Adjunction.comp_homEquiv,
      Equiv.trans_apply, b.homEquiv_naturality_left, b.homEquiv_naturality_right,
      Equiv.apply_symm_apply, a.homEquiv_naturality_right, Equiv.apply_symm_apply,
      R.map_comp, ← hi]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    exact Category.comp_id (z.app i)

  have ringedAux {I : Type (u + 2)} [Category.{u + 1} I]
      {A B C : Type (u + 1)} [Category.{u + 1} A] [Category.{u + 1} B] [Category.{u + 1} C]
      {J : GrothendieckTopology A} {K : GrothendieckTopology B} {H : GrothendieckTopology C}
      [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
      [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
      [H.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
      [HasWeakSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
      [HasWeakSheafify H AddCommGrpCat.{u+1}] [H.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
      {R : Sheaf J CommRingCat.{u+1}} {S : Sheaf K CommRingCat.{u+1}} {T : Sheaf H CommRingCat.{u+1}}
      (φf : Sheaf.RingedToposMorphism R S) (φg : Sheaf.RingedToposMorphism S T)
      (φgf : Sheaf.RingedToposMorphism R T) (t : Sheaf.RingedToposMorphism.Iso φgf (φf.comp φg))
      (F : I ⥤ SheafOfModules.{u+1} (ringCatSheaf R))
      (G : I ⥤ SheafOfModules.{u+1} (ringCatSheaf S))
      (O N : I ⥤ SheafOfModules.{u+1} (ringCatSheaf T))
      (x : F ⟶ G ⋙ Sheaf.moduleDirectImage φf)
      (y : G ⟶ O ⋙ Sheaf.moduleDirectImage φg)
      (z : F ⟶ N ⋙ Sheaf.moduleDirectImage φgf) (p : O ⟶ N)
      (h : z ≫ Functor.whiskerLeft N ((Sheaf.moduleDirectImageTwoIso t).inv ≫
          (Sheaf.moduleDirectImageCompIso φf φg).inv) =
        x ≫ Functor.whiskerRight y (Sheaf.moduleDirectImage φf) ≫
          Functor.whiskerRight p (Sheaf.moduleDirectImage φg ⋙ Sheaf.moduleDirectImage φf)) :
      Functor.whiskerLeft F ((Sheaf.modulePullbackTwoIso t).hom ≫
          (Sheaf.modulePullbackCompIso φf φg).hom) ≫
        Functor.whiskerRight ((((Sheaf.modulePullbackDirectImageAdjunction R S φf).whiskerRight I).homEquiv F G).symm x)
          (Sheaf.modulePullback S T φg) ≫
        (((Sheaf.modulePullbackDirectImageAdjunction S T φg).whiskerRight I).homEquiv G O).symm y ≫ p =
        (((Sheaf.modulePullbackDirectImageAdjunction R T φgf).whiskerRight I).homEquiv F N).symm z :=
    mateAux (Sheaf.modulePullbackDirectImageAdjunction R S φf)
      (Sheaf.modulePullbackDirectImageAdjunction S T φg)
      (Sheaf.modulePullbackDirectImageAdjunction R T (φf.comp φg))
      (Sheaf.modulePullbackDirectImageAdjunction R T φgf)
      (Sheaf.moduleDirectImageTwoIso t) (Sheaf.moduleDirectImageCompIso φf φg)
      (Sheaf.modulePullbackTwoIso t) (Sheaf.modulePullbackCompIso φf φg)
      (Sheaf.modulePullbackTwoIso_def t) (Sheaf.modulePullbackCompIso_def φf φg)
      F G O N x y z p h

  refine fun h => ?_
  exact ringedAux (inducedEtaleRingedToposMorphism f hX hP)
    (inducedEtaleRingedToposMorphism g hP hW)
    (inducedEtaleRingedToposMorphism (g.vcomp f) hX hW)
    (etaleRingedToposCompositionIso f g hX hP hW)
    (smoothAtlasModuleRestriction q hq hX).choose
    (smoothAtlasModuleRestriction (f ≫ q) hfq hP).choose
    (smoothAtlasModuleRestriction (g ≫ (f ≫ q)) hgfq hW).choose
    (smoothAtlasModuleRestriction ((g ≫ f) ≫ q) hgf_q hW).choose
    (smoothRestrictionComposition_exists f q hq hfq hX hP).choose
    (smoothRestrictionComposition_exists g (f ≫ q) hfq hgfq hP hW).choose
    (smoothRestrictionComposition_exists (g ≫ f) q hq hgf_q hX hW).choose
    (smoothRestrictionTwoIso hgf_q hgfq hW (Bicategory.associator g f q)).hom h

end HodgeAtoms.Stack
