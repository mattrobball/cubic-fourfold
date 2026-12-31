module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartFlatComparisonMatesArrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverComponent
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal

attribute [local irreducible] schemeEtaleZariskiModulePresheaf Sheaf.moduleDirectImage

attribute [local instance 1200] CategoryTheory.instHasWeakSheafifyOfHasSheafify
attribute [local instance 1100] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local irreducible] Sheaf.modulePullback inducedEtaleRingedToposMorphism
/-- The conormal model agrees with a flat model after the conormal lift. -/
def chartFlatConormalWitness {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}}
    {p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (u : RelativeConeEmbeddingChart p) :
    let X := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
    let J := etaleTopology X
    let R := structureSheafCommRing X
    let O := site.structureSheafAsSmall.{0,1,1}
    let K := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    let qb := schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)
    let A := inducedFunctor (fun a : SchemeChartEtaleObjectData X => a.object)
    let Z := normalSheafChartEtaleObject u
    let q := qb.obj Z
    let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    ∀ (v : Sheaf.RingedToposMorphism R O)
      (d₀ : v.geometric.R ⋙ sheafToPresheaf J (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj A.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj qb.op)
      (c : v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj Z.object)) ⟶
          (presheafToSheaf K (Type 1)).obj (yoneda.obj q))
      [IsIso c] (D : ChartSliceData R O v Z.object q c)
      (hV : (down.obj q).base.left = u.U),
    let G : QuasicoherentSheaf u.U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q)) :=
      hV ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose
    let fixes (B : QuasicoherentSheaf u.U) := isChartFlatModuleModel F hF hStk site hX u B
      v d₀ D.rEt D.rFl D.vA D.square D.eEt D.eFl hV (G.obj B) rfl
    let T := normalChartSliceModules hX Z.object
    let _hi := u.isClosedImmersion
    let M := u.i.conormal
    let I := (Scheme.Modules.pullback u.i).obj u.i.ker.sheaf
    ∀ (l : SheafOfModules.{1} (ringCatSheaf (R.over Z.object)))
      (t : uliftModulePresheaf.{1} u.U.ringCatSheaf.obj I.val ≅
        schemeEtaleZariskiModulePresheaf u.U (T.obj l)), Prop := by
  intro X J R O K qb A Z q down v d₀ c hc D hV G fixes T hi M I l t
  exact ∃ b, fixes M b ∧ HEq t.hom (conormalLift (i := u.i) ≫ b.hom)

/-- The smooth coefficient comparison is induced by a flat model. -/
def chartFlatSmoothWitness {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}}
    {p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (u : RelativeConeEmbeddingChart p) :
    let X := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
    let J := etaleTopology X
    let R := structureSheafCommRing X
    let O := site.structureSheafAsSmall.{0,1,1}
    let K := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    let qb := schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)
    let A := inducedFunctor (fun a : SchemeChartEtaleObjectData X => a.object)
    let Z := normalSheafChartEtaleObject u
    let q := qb.obj Z
    let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    ∀ (v : Sheaf.RingedToposMorphism R O)
      (d₀ : v.geometric.R ⋙ sheafToPresheaf J (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj A.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj qb.op)
      (c : v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj Z.object)) ⟶
          (presheafToSheaf K (Type 1)).obj (yoneda.obj q))
      [IsIso c] (D : ChartSliceData R O v Z.object q c)
      (hV : (down.obj q).base.left = u.U),
    let G : QuasicoherentSheaf u.U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q)) :=
      hV ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose
    let fixes (B : QuasicoherentSheaf u.U) := isChartFlatModuleModel F hF hStk site hX u B
      v d₀ D.rEt D.rFl D.vA D.square D.eEt D.eFl hV (G.obj B) rfl
    let T := normalChartSliceModules hX Z.object
    ∀ (H : QuasicoherentSheaf u.U)
      (r : SheafOfModules.{1} (ringCatSheaf (R.over Z.object)))
      (z : uliftModulePresheaf.{1} u.U.ringCatSheaf.obj H.obj.val ≅
        schemeEtaleZariskiModulePresheaf u.U (T.obj r)), Prop := by
  intro X J R O K qb A Z q down v d₀ c hc D hV G fixes T H r z
  exact ∃ b, fixes H b ∧ HEq z b

end HodgeAtoms.Stack.CotangentLocal
