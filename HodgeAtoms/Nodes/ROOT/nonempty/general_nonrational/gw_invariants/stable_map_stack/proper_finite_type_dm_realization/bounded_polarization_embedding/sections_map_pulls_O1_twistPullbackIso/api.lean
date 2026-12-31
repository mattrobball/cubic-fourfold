module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.sections_map_pulls_O1_twistPullbackIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.sections_map_pulls_O1_twistPullbackIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.api
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pullback

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open ProjectiveBundles.projectiveBundle GradedQuasicoherentAlgebra

namespace HodgeAtoms

/-- On a smaller open, the twist comparison pulls a section through the two
relative Proj morphisms in succession. -/
theorem sectionsMapPullsO1_twistPullbackIso_app {X Y : Scheme} (c : X ⟶ Y)
    (F : QuasicoherentSheaf Y) :
    let A := (gradedSymmetricAlgebra Y).obj F
    let B := (GradedQuasicoherentAlgebra.pullback c).obj A
    let C := (gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback c).obj F)
    let φ : B.obj ⟶ C.obj := (pullbackGradedSymmetricAlgebraIso c F).hom.hom
    let hφ := fun (U : X.Opens) (_ : IsAffineOpen U) ↦ CommMon.irrelevant_le_map_of_isIso φ U
    let i := CommMon.relativeProjMap φ hφ
    let f : C.obj.relativeProj ⟶ A.obj.relativeProj := pullbackHom c F
    let e : (Scheme.Modules.pullback f).obj (A.obj.relativeProjTwistingSheaf 1) ≅
        C.obj.relativeProjTwistingSheaf 1 := sectionsMapPullsO1_twistPullbackIso c F
    ∀ (U : A.obj.relativeProj.Opens) (V : B.obj.relativeProj.Opens)
      (W : C.obj.relativeProj.Opens) (hU : W ≤ f ⁻¹ᵁ U)
      (hV : V ≤ relativeProjPullbackHom A c ⁻¹ᵁ U) (hW : W ≤ i ⁻¹ᵁ V)
      (s : Γ(A.obj.relativeProjTwistingSheaf 1, U)),
      e.hom.app W
        (f.pullbackSectionsLE (A.obj.relativeProjTwistingSheaf 1) U W hU s) =
      (CommMon.relativeProjTwistingSheafMap φ hφ 1).app W
        (i.pullbackSectionsLE (B.obj.relativeProjTwistingSheaf 1) V W hW
          ((relativeProjPullbackTwistingSheafHom A c 1).app V
            ((relativeProjPullbackHom A c).pullbackSectionsLE (A.obj.relativeProjTwistingSheaf 1) U V hV s))) := by
  have aux {P Q R : Scheme} (f : P ⟶ R) (i j : P ⟶ Q) (g : Q ⟶ R)
      (hf : f = i ≫ g) (hi : i = j) (M : R.Modules) (N : Q.Modules) (L : P.Modules)
      (a : (Scheme.Modules.pullback g).obj M ≅ N)
      (b : (Scheme.Modules.pullback j).obj N ≅ L)
      (U : R.Opens) (V : Q.Opens) (W : P.Opens)
      (hU : W ≤ f ⁻¹ᵁ U) (hV : V ≤ g ⁻¹ᵁ U) (hW : W ≤ j ⁻¹ᵁ V) (s : Γ(M, U)) :
      let d : (Scheme.Modules.pullback i).obj N ≅ L := by rw [hi]; exact b
      let e : (Scheme.Modules.pullback f).obj M ≅ L := by
        rw [hf]
        exact ((Scheme.Modules.pullbackComp i g).symm.app M) ≪≫
          (Scheme.Modules.pullback i).mapIso a ≪≫ d
      e.hom.app W (f.pullbackSectionsLE M U W hU s) =
        b.hom.app W (j.pullbackSectionsLE N V W hW (a.hom.app V
          (g.pullbackSectionsLE M U V hV s))) := by
    subst f i
    exact congrArg (b.hom.app W)
      (g.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE M U j V hV a.hom hW s)
  intro A B C φ hφ i f e U V W hU hV hW s
  have hf : pullbackHom c F = (relativeProjPullbackIso c F).hom ≫
      relativeProjPullbackHom A c :=
    (Iso.hom_inv_id_assoc (relativeProjPullbackIso c F) (pullbackHom c F)).symm.trans
      (congrArg (CategoryStruct.comp (relativeProjPullbackIso c F).hom)
        (relativeProjPullbackIso_inv_pullbackHom c F))
  exact aux (pullbackHom c F) (relativeProjPullbackIso c F).hom i
    (relativeProjPullbackHom A c) hf (relativeProjPullbackIso_hom c F)
    (A.obj.relativeProjTwistingSheaf 1) (B.obj.relativeProjTwistingSheaf 1)
    (C.obj.relativeProjTwistingSheaf 1)
    (@asIso _ _ _ _ _ (isIso_relativeProjPullbackTwistingSheafHom A c 1))
    (@asIso _ _ _ _ _ (CommMon.isIso_relativeProjTwistingSheafMap_of_epi_one φ hφ 1
      (isGeneratedInDegreeOne_gradedSymmetricAlgebra _))) U V W hU hV hW s

end HodgeAtoms
