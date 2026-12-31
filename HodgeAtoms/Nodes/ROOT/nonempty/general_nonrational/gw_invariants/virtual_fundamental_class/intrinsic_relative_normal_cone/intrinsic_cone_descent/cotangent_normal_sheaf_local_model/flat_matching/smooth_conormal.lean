module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.smooth_adjoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.kernel_derivation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.ringmap_sections

public section
open CategoryTheory Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

universe u

/-- A chain projection on the extended cotangent complex defines a linear
conormal map. It evaluates the pulled polynomial generator difference on
each relation, and is induced by the adjoint map on ordinary differentials. -/
theorem smoothProjection_conormal
    {D : Type (u+1)} [SmallCategory D] {J : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {A B C : Sheaf J CommRingCat.{u+1}} (α : A ⟶ B) (β : B ⟶ C)
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf B))]
    {F : SheafOfModules.{u+1} (ringCatSheaf B) ⥤ SheafOfModules.{u+1} (ringCatSheaf C)}
    {R : SheafOfModules.{u+1} (ringCatSheaf C) ⥤ SheafOfModules.{u+1} (ringCatSheaf B)}
    [F.Additive] (adj : F ⊣ R)
    {G : SheafOfModules.{u+1} (ringCatSheaf C)} :
    let L := cotangentCochainComplexOfSheafMap α
    let Ω := (sheafDifferentialPair α).1
    let aug := (cotangentDegreeZeroAugmentation_existsUnique α).choose
    let ψ := (sheafCompose J (forget₂ CommRingCat RingCat.{u+1})).map β ≫
      (Functor.sheafPushforwardContinuousId RingCat.{u+1} J).inv.app (ringCatSheaf C)
    let flatC := SheafOfModules.toSheaf (ringCatSheaf C) ⋙ sheafCompose J (forget AddCommGrpCat.{u+1})
    let flatB := SheafOfModules.toSheaf (ringCatSheaf B) ⋙ sheafCompose J (forget AddCommGrpCat.{u+1})
    ∀ (u₀ : R ⋙ flatB ≅ flatC),
    (∃ m : R.obj G ⟶ (SheafOfModules.pushforward.{u+1} (F := 𝟭 D) ψ).obj G,
      ∀ V x, (m.val.app V).hom x = (u₀.hom.app G).hom.app V x) →
    ∀ (p : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L ⟶
      (CochainComplex.singleFunctor _ 0).obj G),
    let p₀ := p.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 G).hom
    ∃ (t : Ω ⟶ R.obj G) (f : cotangentKernelInQuotientRing β ⟶ G),
      adj.homEquiv (L.X 0) G p₀ = aug.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 Ω).hom ≫ t ∧
      ∀ (V : D) (s : (cotangentKernelInSourceRing β).val.obj (op V)),
        let x := cotangentKernelSectionValue β s
        let e₀ := (((AlgebraicTopology.alternatingFaceMapComplex _).obj
            (cotangentSimplicialModuleOfSheafMap α)).extendXIso ComplexShape.embeddingDownNat
              (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv
        let ξ := e₀.val.app (op V)
          (cotangentSheafGenerator α 0 V (MvPolynomial.X x) -
            cotangentSheafGenerator α 0 V (MvPolynomial.X (0 : B.obj.obj (op V))))
        p₀.val.app (op V) ((u₀.hom.app (F.obj (L.X 0))).hom.app (op V)
          ((flatB.map (adj.unit.app (L.X 0))).hom.app (op V) ξ)) =
            (f.val.app (op V)).hom (cotangentKernelSectionClass β s) ∧
        (f.val.app (op V)).hom (cotangentKernelSectionClass β s) =
          (u₀.hom.app G).hom.app (op V) (t.val.app (op V) ((sheafDifferentialPair α).2.d x)) := by
  intro L Ω aug ψ flatC flatB u₀ hrest p p₀
  obtain ⟨t, ht, hv⟩ := smoothProjection_sections α adj p
  obtain ⟨m, hm⟩ := hrest
  obtain ⟨f, hf⟩ := cotangentKernelDerivation α β G
    ((sheafDifferentialPair α).2.postcomp (t ≫ m).val)
  refine ⟨t, f, ht, ?_⟩
  intro V s x e₀ ξ
  have h : (f.val.app (op V)).hom (cotangentKernelSectionClass β s) =
      (u₀.hom.app G).hom.app (op V) (t.val.app (op V) ((sheafDifferentialPair α).2.d x)) :=
    (hf V s).trans (hm (op V) _)
  refine ⟨?_, h⟩
  refine (hv u₀ V x 0).trans ?_
  refine Eq.trans ?_ h.symm
  rw [map_zero, sub_zero]

end HodgeAtoms.Stack
