module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.test_evaluation
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.native_test
public section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

open Scheme.Modules

set_option backward.isDefEq.respectTransparency false in
/-- Realized modules on the flat slice have the scheme sections of the
chosen test functor, naturally, semilinearly and compatibly with points. -/
theorem markedRealizationTests {Base U : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (q : AsSmall.{1} F.CoGrothendieck)
    (hq : (AsSmall.down.obj q).base.left = U) (N : QuasicoherentSheaf U) :
    let test := normalSheafChartTests F q hq
    let real := flatSlice_vectorModuleRealization F site q
    let R := site.structureSheafAsSmall.{0,1,1}.over q
    let toFlat : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf R) :=
      hq ▸ real.choose_spec.choose
    let M := toFlat.obj N
    let r : ∀ W : Over q, (ringCatSheaf R).obj.obj (op W) ≃+* Γ((test.obj W).left, ⊤) :=
      fun W => (real.choose.app (op W)).ringCatIsoToRingEquiv.trans ULift.ringEquiv.{0,1}
    let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    let project := Over.post (X := q) down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (down.obj q).base
    ∃ a : ∀ V, M.val.obj (op V) ≃+ Γ((pullback (test.obj V).hom).obj N.obj, ⊤),
      (∀ {V W} (f : W ⟶ V) s, a W (M.val.map f.op s) =
        bigSectionsRestrict N.obj (test.map f) (a V s)) ∧
      (∀ V (c : (ringCatSheaf R).obj.obj (op V)) s, a V (c • s) = r V c • a V s) ∧
      (∀ (V : Over q) (W : U.Opens)
          (o : IsOpenImmersion (project.obj V).hom) (h : HEq (project.obj V).hom.opensRange W),
        ∃ (o' : IsOpenImmersion (test.obj V).hom) (h' : HEq (test.obj V).hom.opensRange W),
        ∀ (s : N.obj.val.obj (op W)) (x : M.val.obj (op V)),
          (real.choose_spec.choose_spec.2.choose.hom.app (hq.symm ▸ N)).app (op V)
            ((eqToHom (congrArg (fun B => B.val.obj (op V))
              (chartTransportModuleObj hq real.choose_spec.choose N))) x) =
              ULift.up (chartNativeFlatOpenSection hq (project.obj V) N W o h s) →
          a V x = chartNativeFlatOpenSection rfl (test.obj V) N W o' h' s) ∧
      ∀ (V : Over q) (x : test.obj V ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op N)).X)
        (ξ : (SheafOfModules.dual M).val.obj (op V)),
      isChartFlatDualPoint F site q hq N V x ξ →
      ∀ (W : Over q) (f : W ⟶ V) (s : M.val.obj (op W)),
        r W (evaluateSheafDualSection R M W s ((SheafOfModules.dual M).val.map f.op ξ)) =
          (relativeSpecSymmetricAlgebraPullbackHomEquiv N (test.obj W) (test.map f ≫ x)).app ⊤
            (a W s) := by
  subst U
  intro test real R toFlat M r down p
  let i : test ≅ p := CategoryTheory.Functor.isoWhiskerLeft p (Over.mapId _) ≪≫
    CategoryTheory.Functor.rightUnitor p
  obtain ⟨e, he, hs, -, hval⟩ := markedTestSections i N
  let modules := real.choose_spec.choose_spec.2.choose
  let b (W : Over q) : M.val.obj (op W) ≃+ Γ((pullback (p.obj W).hom).obj N.obj, ⊤) :=
    (((modules.app N).app (op W)).addCommGroupIsoToAddEquiv).trans AddEquiv.ulift.{0,1}
  refine ⟨fun W => (b W).trans (e W), ?_, ?_, ?_, ?_⟩
  · intro V W f s
    refine (congrArg (e W) ?_).trans (he f (b V s))
    exact congrArg ULift.down.{1,0} (ConcreteCategory.congr_hom
      ((modules.hom.app N).naturality f.op) s)
  · intro V c s
    have hb : b V (c • s) = r V c • b V s :=
      congrArg ULift.down.{1,0} (real.choose_spec.choose_spec.2.choose_spec N (op V) c s)
    have hi : (i.hom.app V).left = 𝟙 (p.obj V).left := Category.comp_id _
    refine (congrArg (e V) hb).trans ((hs V (r V c) (b V s)).trans ?_)
    rw [hi, Scheme.Hom.id_appTop]
    rfl
  · intro V W o h
    obtain ⟨o', h', ht⟩ := markedNativeTest (i.app V) N W o h
    refine ⟨o', h', fun s x hx => ?_⟩
    have hb : b V x = chartNativeFlatOpenSection rfl (p.obj V) N W o h s :=
      congrArg ULift.down.{1,0} hx
    refine (hval V (b V x)).trans ?_
    rw [hb]
    exact ht s
  · intro V x ξ hx W f s
    have hi : i.hom.app W = (Over.mapId _).hom.app (p.obj W) := Category.comp_id _
    have hw := hval W (b W s)
    rw [hi] at hw
    exact (markedTestEvaluation F site q N V x ξ hx W f s).trans
      (congrArg (fun z => (relativeSpecSymmetricAlgebraPullbackHomEquiv N
        (test.obj W) (test.map f ≫ x)).app ⊤ z) hw.symm)

end HodgeAtoms.Stack
