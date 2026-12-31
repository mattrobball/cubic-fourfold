module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation


public section
open CategoryTheory Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {D : Type w} [SmallCategory D] {J : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B C : Sheaf J CommRingCat.{w}}

omit [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- Evaluation on the image of the unit is evaluation of the adjoint,
under the specified identification of underlying sheaves. -/
theorem ringMapAdjoint_section
    {F : SheafOfModules.{w} (ringCatSheaf B) ⥤ SheafOfModules.{w} (ringCatSheaf C)}
    {R : SheafOfModules.{w} (ringCatSheaf C) ⥤ SheafOfModules.{w} (ringCatSheaf B)}
    (adj : F ⊣ R)
    {M : SheafOfModules.{w} (ringCatSheaf B)} {G : SheafOfModules.{w} (ringCatSheaf C)}
    (p : F.obj M ⟶ G) :
    let flatB := SheafOfModules.toSheaf (ringCatSheaf B) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let flatC := SheafOfModules.toSheaf (ringCatSheaf C) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    ∀ (u : R ⋙ flatB ≅ flatC) (V : D) (ξ : M.val.obj (op V)),
      p.val.app (op V) ((u.hom.app (F.obj M)).hom.app (op V)
        ((flatB.map (adj.unit.app M)).hom.app (op V) ξ)) =
      (u.hom.app G).hom.app (op V) ((adj.homEquiv M G p).val.app (op V) ξ) := by
  intro flatB flatC u V ξ
  rw [Adjunction.homEquiv_unit]
  exact congrArg (fun f => f.hom.app (op V) ((flatB.map (adj.unit.app M)).hom.app (op V) ξ))
    (u.hom.naturality p).symm

/-- Any map factoring through the ordinary differential augmentation reads
differences of polynomial generators as differences of ordinary differentials. -/
theorem smoothProjection_generator (α : A ⟶ B)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    {N : SheafOfModules.{w} (ringCatSheaf B)} :
    let L := cotangentCochainComplexOfSheafMap α
    let Ω := (sheafDifferentialPair α).1
    let aug := (cotangentDegreeZeroAugmentation_existsUnique α).choose
    ∀ (p : L.X 0 ⟶ N) (t : Ω ⟶ N),
      p = aug.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 Ω).hom ≫ t →
      ∀ (V : D) (x y : B.obj.obj (op V)),
        let e₀ := (((AlgebraicTopology.alternatingFaceMapComplex _).obj
            (cotangentSimplicialModuleOfSheafMap α)).extendXIso ComplexShape.embeddingDownNat
              (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv
        let ξ := e₀.val.app (op V)
          (cotangentSheafGenerator α 0 V (MvPolynomial.X x) -
            cotangentSheafGenerator α 0 V (MvPolynomial.X y))
        p.val.app (op V) ξ = t.val.app (op V)
          ((sheafDifferentialPair α).2.d x - (sheafDifferentialPair α).2.d y) := by
  intro L Ω aug p t ht V x y e₀ ξ
  subst p
  apply congrArg (t.val.app (op V))
  have h := (cotangentDegreeZeroAugmentation_existsUnique α).choose_spec.1 V
  let a := e₀ ≫ aug.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 Ω).hom
  refine (map_sub (a.val.app (op V)).hom
    (cotangentSheafGenerator α 0 V (MvPolynomial.X x))
    (cotangentSheafGenerator α 0 V (MvPolynomial.X y))).trans ?_
  exact congrArg₂ (· - ·) (h x) (h y)

end HodgeAtoms.Stack
