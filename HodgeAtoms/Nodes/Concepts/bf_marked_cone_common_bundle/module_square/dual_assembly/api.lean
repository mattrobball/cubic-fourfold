module
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.exact_ringed.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.restriction_dual.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.dual_cube.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.ringed_topos_derived_pullback_square_monoidal
public section
open CategoryTheory CategoryTheory.Sheaf Limits DerivedCategory MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u
attribute [local irreducible] modulePullback ringedToposTotalLeftPullback
attribute [local instance] _root_.Child1
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "D[" F "]" => Functor.mapDerivedCategory F
local notation "H[" F "]" => Functor.mapDerivedCategoryCompHomologyFunctorIso F 1
local notation "P[" f "]" => modulePullback _ _ f
local notation "L[" f "]" => ringedToposTotalLeftPullback _ _ f
local notation "η[" f "]" => ringedToposPullbackCochainComparison _ _ f
local notation "m[" a "]" => NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)
local notation "S[" f "," b "," c "," d "," e "]" =>
  ringedToposDerivedPullbackSquareIso f b c d e

private theorem markedCochainFactorCancel {C : Type*} [Category* C] {A B D E : C}
    (k : D ≅ E) {a : A ⟶ D} {b : A ⟶ B} {c : B ⟶ E} (h : a ≫ k.hom = b ≫ c) :
    a = b ≫ c ≫ k.inv := by
  rw [← Category.assoc, k.eq_comp_inv]
  exact h

/-- A compatible cube of ringed pullbacks transports the two restricted duals
along the exact models and induces the prescribed square on first homology. -/
theorem markedDualCubeAssembly
    {C D : Type (u+1)} [SmallCategory C] [SmallCategory D]
    {C' D' : Type (u+1)} [SmallCategory C'] [SmallCategory D']
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    {U : C} {V : D} {U' : C'} {V' : D'}
    {R : Sheaf J CommRingCat.{u+1}} {T : Sheaf K CommRingCat.{u+1}}
    {R' : Sheaf J' CommRingCat.{u+1}} {T' : Sheaf K' CommRingCat.{u+1}}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasWeakSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{u+1}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [((SheafOfModules.overFunctor.{u+1} (ringCatSheaf R) U)).Additive] [PreservesFiniteLimits ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf R) U))]
    [PreservesFiniteColimits ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf R) U))]
    [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasWeakSheafify J' AddCommGrpCat.{u+1}] [J'.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [(J'.over U').HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasWeakSheafify (J'.over U') AddCommGrpCat.{u+1}] [(J'.over U').WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [((SheafOfModules.overFunctor.{u+1} (ringCatSheaf R') U')).Additive] [PreservesFiniteLimits ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf R') U'))]
    [PreservesFiniteColimits ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf R') U'))]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasWeakSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{u+1}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [((SheafOfModules.overFunctor.{u+1} (ringCatSheaf T) V)).Additive] [PreservesFiniteLimits ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf T) V))]
    [PreservesFiniteColimits ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf T) V))]
    [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasWeakSheafify K' AddCommGrpCat.{u+1}] [K'.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [(K'.over V').HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasWeakSheafify (K'.over V') AddCommGrpCat.{u+1}] [(K'.over V').WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [((SheafOfModules.overFunctor.{u+1} (ringCatSheaf T') V')).Additive] [PreservesFiniteLimits ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf T') V'))]
    [PreservesFiniteColimits ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf T') V'))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (R)))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (T)))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (R')))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (T')))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (T.over V)))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (R'.over U')))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (T'.over V')))]
    (v : RingedToposMorphism R T) (v' : RingedToposMorphism R' T')
    (f : RingedToposMorphism R R') (φ : RingedToposMorphism T T')
    (s : RingedToposMorphism.Iso (f.comp v') (v.comp φ))
    (r : RingedToposMorphism R (R.over U)) (r' : RingedToposMorphism R' (R'.over U'))
    (l : RingedToposMorphism T (T.over V)) (l' : RingedToposMorphism T' (T'.over V'))
    (w : RingedToposMorphism (R.over U) (T.over V))
    (w' : RingedToposMorphism (R'.over U') (T'.over V'))
    (h : RingedToposMorphism (R.over U) (R'.over U'))
    (g : RingedToposMorphism (T.over V) (T'.over V'))
    (c : RingedToposMorphism.Iso (r.comp w) (v.comp l))
    (c' : RingedToposMorphism.Iso (r'.comp w') (v'.comp l'))
    (i : RingedToposMorphism.Iso (f.comp r') (r.comp h))
    (j : RingedToposMorphism.Iso (φ.comp l') (l.comp g))
    (e : RingedToposMorphism.Iso (w.comp g) (h.comp w'))
    (cube : ∀ X, (L[g]).map ((S[r,l,v,w,c]).inv.app X) ≫
      (S[φ,g,l,l',j]).hom.app ((L[v]).obj X) ≫ (L[l']).map ((S[f,φ,v,v',s]).hom.app X) =
      (S[w,w',h,g,e]).inv.app ((L[r]).obj X) ≫ (L[w']).map ((S[f,h,r,r',i]).hom.app X) ≫
      (S[r',l',v',w',c']).inv.app ((L[f]).obj X))
    (ρ : P[r] ≅ (SheafOfModules.overFunctor.{u+1} (ringCatSheaf R) U))
    (ρ' : P[r'] ≅ (SheafOfModules.overFunctor.{u+1} (ringCatSheaf R') U'))
    (σ : P[l] ≅ (SheafOfModules.overFunctor.{u+1} (ringCatSheaf T) V))
    (σ' : P[l'] ≅ (SheafOfModules.overFunctor.{u+1} (ringCatSheaf T') V'))
    (X : DerivedCategory (SheafOfModules.{u+1} (ringCatSheaf R))) (Y : DerivedCategory (SheafOfModules.{u+1} (ringCatSheaf R'))) (τ : (L[f]).obj X ≅ Y)
    (G : (SheafOfModules.{u+1} (ringCatSheaf T)) ⥤ (SheafOfModules.{u+1} (ringCatSheaf T'))) (B : (SheafOfModules.{u+1} (ringCatSheaf (T.over V))) ⥤ (SheafOfModules.{u+1} (ringCatSheaf (T'.over V'))))
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [B.Additive] [PreservesFiniteLimits B] [PreservesFiniteColimits B]
    (γ : P[φ] ≅ G) (β : P[g] ≅ B) (d : L[φ] ≅ D[G]) (b : L[g] ≅ D[B])
    (j₀ : (SheafOfModules.overFunctor.{u+1} (ringCatSheaf T) V) ⋙ B ≅ G ⋙ (SheafOfModules.overFunctor.{u+1} (ringCatSheaf T') V'))
    (hj₀ : ∀ Z, ((modulePullbackCompIso l g).inv ≫ (modulePullbackTwoIso j).inv ≫
      (modulePullbackCompIso φ l').hom).app Z ≫ σ'.hom.app ((P[φ]).obj Z) ≫
      ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf T') V')).map (γ.hom.app Z) =
      β.hom.app ((P[l]).obj Z) ≫ B.map (σ.hom.app Z) ≫ j₀.hom.app Z) :
    letI : (P[r]).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ r).choose
    letI : (P[r']).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ r').choose
    letI : (P[l]).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ l).choose
    letI : (P[l']).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ l').choose
    letI : (P[φ]).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose
    letI : (P[g]).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ g).choose
    letI := derived_monoidal_structure T
    letI := (derivedSheafMonoidalClosed T).some
    letI := derived_monoidal_structure T'
    letI := (derivedSheafMonoidalClosed T').some
    letI := derived_monoidal_structure (T.over V)
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    letI := derived_monoidal_structure (T'.over V')
    letI := (derivedSheafMonoidalClosed (T'.over V')).some
    letI : (L[l]).Monoidal := (pullback_symmetric_monoidal _ _ l).toMonoidal
    letI : (L[l']).Monoidal := (pullback_symmetric_monoidal _ _ l').toMonoidal
    letI : (L[φ]).Monoidal := (pullback_symmetric_monoidal _ _ φ).toMonoidal
    letI : (L[g]).Monoidal := (pullback_symmetric_monoidal _ _ g).toMonoidal
    ∀ (_hd : ∀ Z, d.hom.app (Q.obj Z) = (η[φ]).app Z ≫
        Q.map ((m[γ.hom]).app Z) ≫ (Functor.mapDerivedCategoryFactors G).inv.app Z)
      (_hb : ∀ Z, b.hom.app (Q.obj Z) = (η[g]).app Z ≫
        Q.map ((m[β.hom]).app Z) ≫ (Functor.mapDerivedCategoryFactors B).inv.app Z)
      (u : (ihom ((L[w]).obj (((Functor.mapDerivedCategory
          (C₁ := (SheafOfModules.{u+1} (ringCatSheaf R)))
          (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (R.over U))))
          (SheafOfModules.overFunctor.{u+1} (ringCatSheaf R) U))).obj X))).obj (𝟙_ _) ≅
        ((Functor.mapDerivedCategory
          (C₁ := (SheafOfModules.{u+1} (ringCatSheaf T)))
          (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (T.over V))))
          (SheafOfModules.overFunctor.{u+1} (ringCatSheaf T) V))).obj ((ihom ((L[v]).obj X)).obj (𝟙_ _)))
      (u' : (ihom ((L[w']).obj (((Functor.mapDerivedCategory
          (C₁ := (SheafOfModules.{u+1} (ringCatSheaf R')))
          (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (R'.over U'))))
          (SheafOfModules.overFunctor.{u+1} (ringCatSheaf R') U'))).obj Y))).obj (𝟙_ _) ≅
        ((Functor.mapDerivedCategory
          (C₁ := (SheafOfModules.{u+1} (ringCatSheaf T')))
          (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (T'.over V'))))
          (SheafOfModules.overFunctor.{u+1} (ringCatSheaf T') V'))).obj ((ihom ((L[v']).obj Y)).obj (𝟙_ _))),
    isDerivedDualBaseChangeIso U V R T v r l w c ρ σ X u →
    isDerivedDualBaseChangeIso U' V' R' T' v' r' l' w' c' ρ' σ' Y u' →
    ∃ (E : L[r] ≅ (Functor.mapDerivedCategory
          (C₁ := (SheafOfModules.{u+1} (ringCatSheaf R)))
          (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (R.over U))))
          (SheafOfModules.overFunctor.{u+1} (ringCatSheaf R) U)))
      (E' : L[r'] ≅ (Functor.mapDerivedCategory
          (C₁ := (SheafOfModules.{u+1} (ringCatSheaf R')))
          (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (R'.over U'))))
          (SheafOfModules.overFunctor.{u+1} (ringCatSheaf R') U')))
      (a : L[l] ≅ (Functor.mapDerivedCategory
          (C₁ := (SheafOfModules.{u+1} (ringCatSheaf T)))
          (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (T.over V))))
          (SheafOfModules.overFunctor.{u+1} (ringCatSheaf T) V)))
      (a' : L[l'] ≅ (Functor.mapDerivedCategory
          (C₁ := (SheafOfModules.{u+1} (ringCatSheaf T')))
          (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (T'.over V'))))
          (SheafOfModules.overFunctor.{u+1} (ringCatSheaf T') V'))),
      (∀ Z, E.hom.app (Q.obj Z) = (η[r]).app Z ≫
        Q.map ((m[ρ.hom]).app Z) ≫
        (Functor.mapDerivedCategoryFactors
          (C₁ := (SheafOfModules.{u+1} (ringCatSheaf R)))
          (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (R.over U))))
          (SheafOfModules.overFunctor.{u+1} (ringCatSheaf R) U)).inv.app Z) ∧
      (∀ Z, E'.hom.app (Q.obj Z) = (η[r']).app Z ≫
        Q.map ((m[ρ'.hom]).app Z) ≫
        (Functor.mapDerivedCategoryFactors
          (C₁ := (SheafOfModules.{u+1} (ringCatSheaf R')))
          (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (R'.over U'))))
          (SheafOfModules.overFunctor.{u+1} (ringCatSheaf R') U')).inv.app Z) ∧
      (∀ Z, a.hom.app (Q.obj Z) = (η[l]).app Z ≫
        Q.map ((m[σ.hom]).app Z) ≫
        (Functor.mapDerivedCategoryFactors
          (C₁ := (SheafOfModules.{u+1} (ringCatSheaf T)))
          (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (T.over V))))
          (SheafOfModules.overFunctor.{u+1} (ringCatSheaf T) V)).inv.app Z) ∧
      (∀ Z, a'.hom.app (Q.obj Z) = (η[l']).app Z ≫
        Q.map ((m[σ'.hom]).app Z) ≫
        (Functor.mapDerivedCategoryFactors
          (C₁ := (SheafOfModules.{u+1} (ringCatSheaf T')))
          (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (T'.over V'))))
          (SheafOfModules.overFunctor.{u+1} (ringCatSheaf T') V')).inv.app Z) ∧
      ∃ I : (Functor.mapDerivedCategory
          (C₁ := (SheafOfModules.{u+1} (ringCatSheaf T)))
          (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (T.over V))))
          (SheafOfModules.overFunctor.{u+1} (ringCatSheaf T) V)) ⋙ D[B] ≅ D[G] ⋙ (Functor.mapDerivedCategory
          (C₁ := (SheafOfModules.{u+1} (ringCatSheaf T')))
          (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (T'.over V'))))
          (SheafOfModules.overFunctor.{u+1} (ringCatSheaf T') V')),
        (∀ Z, (homologyFunctor (SheafOfModules.{u+1} (ringCatSheaf (T'.over V'))) 1).map (I.hom.app Z) ≫
          ((Functor.mapDerivedCategoryCompHomologyFunctorIso
          (C₁ := (SheafOfModules.{u+1} (ringCatSheaf T')))
          (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (T'.over V'))))
          (SheafOfModules.overFunctor.{u+1} (ringCatSheaf T') V') 1)).hom.app ((D[G]).obj Z) ≫ ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf T') V')).map ((H[G]).hom.app Z) =
          (H[B]).hom.app (((Functor.mapDerivedCategory
          (C₁ := (SheafOfModules.{u+1} (ringCatSheaf T)))
          (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (T.over V))))
          (SheafOfModules.overFunctor.{u+1} (ringCatSheaf T) V))).obj Z) ≫ B.map (((Functor.mapDerivedCategoryCompHomologyFunctorIso
          (C₁ := (SheafOfModules.{u+1} (ringCatSheaf T)))
          (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (T.over V))))
          (SheafOfModules.overFunctor.{u+1} (ringCatSheaf T) V) 1)).hom.app Z) ≫
            j₀.hom.app ((homologyFunctor (SheafOfModules.{u+1} (ringCatSheaf T)) 1).obj Z)) ∧
        let p := (L[h]).mapIso (E.symm.app X) ≪≫ (S[f,h,r,r',i]).app X ≪≫
          (L[r']).mapIso τ ≪≫ E'.app Y
        (b.inv.app _ ≫ monoidalInternalDualComparison (L[g]) _ ≫
          (pre ((L[w']).map p.inv ≫ (S[w,w',h,g,e]).hom.app _)).app (𝟙_ _)) ≫ u'.hom =
          (D[B]).map u.hom ≫ I.hom.app _ ≫ ((Functor.mapDerivedCategory
          (C₁ := (SheafOfModules.{u+1} (ringCatSheaf T')))
          (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (T'.over V'))))
          (SheafOfModules.overFunctor.{u+1} (ringCatSheaf T') V'))).map
            (d.inv.app _ ≫ monoidalInternalDualComparison (L[φ]) _ ≫
              (pre ((L[v']).map τ.inv ≫ (S[f,φ,v,v',s]).inv.app X)).app (𝟙_ _)) := by
  let := derived_monoidal_structure T
  let := (derivedSheafMonoidalClosed T).some
  let := derived_monoidal_structure T'
  let := (derivedSheafMonoidalClosed T').some
  let := derived_monoidal_structure (T.over V)
  let := (derivedSheafMonoidalClosed (T.over V)).some
  let := derived_monoidal_structure (T'.over V')
  let := (derivedSheafMonoidalClosed (T'.over V')).some
  let : (L[l]).Monoidal := (pullback_symmetric_monoidal _ _ l).toMonoidal
  let : (L[l']).Monoidal := (pullback_symmetric_monoidal _ _ l').toMonoidal
  let : (L[φ]).Monoidal := (pullback_symmetric_monoidal _ _ φ).toMonoidal
  let : (L[g]).Monoidal := (pullback_symmetric_monoidal _ _ g).toMonoidal
  intro hd hb u u' hu hu'
  obtain ⟨E,a,hE,ha,hu⟩ := markedRestrictionDual U V R T v r l w c ρ σ X u hu
  obtain ⟨E',a',hE',ha',hu'⟩ := markedRestrictionDual U' V' R' T' v' r' l' w' c' ρ' σ' Y u' hu'
  refine ⟨E,E',a,a',?_,?_,?_,?_,?_⟩
  · intro Z
    exact markedCochainFactorCancel
      ((Functor.mapDerivedCategoryFactors
          (C₁ := (SheafOfModules.{u+1} (ringCatSheaf R)))
          (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (R.over U))))
          (SheafOfModules.overFunctor.{u+1} (ringCatSheaf R) U)).app Z) (hE Z)
  · intro Z
    exact markedCochainFactorCancel
      ((Functor.mapDerivedCategoryFactors
          (C₁ := (SheafOfModules.{u+1} (ringCatSheaf R')))
          (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (R'.over U'))))
          (SheafOfModules.overFunctor.{u+1} (ringCatSheaf R') U')).app Z) (hE' Z)
  · intro Z
    exact markedCochainFactorCancel
      ((Functor.mapDerivedCategoryFactors
          (C₁ := (SheafOfModules.{u+1} (ringCatSheaf T)))
          (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (T.over V))))
          (SheafOfModules.overFunctor.{u+1} (ringCatSheaf T) V)).app Z) (ha Z)
  · intro Z
    exact markedCochainFactorCancel
      ((Functor.mapDerivedCategoryFactors
          (C₁ := (SheafOfModules.{u+1} (ringCatSheaf T')))
          (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (T'.over V'))))
          (SheafOfModules.overFunctor.{u+1} (ringCatSheaf T') V')).app Z) (ha' Z)
  obtain ⟨I,hI,hH⟩ := markedExactRingedSquare φ g l l' j
    ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf T) V)) B G
      ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf T') V')) σ β γ σ' a b d a'
    (fun Z => markedCochainFactorCancel
      ((Functor.mapDerivedCategoryFactors
          (C₁ := (SheafOfModules.{u+1} (ringCatSheaf T)))
          (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (T.over V))))
          (SheafOfModules.overFunctor.{u+1} (ringCatSheaf T) V)).app Z) (ha Z)) hb hd
    (fun Z => markedCochainFactorCancel
      ((Functor.mapDerivedCategoryFactors
          (C₁ := (SheafOfModules.{u+1} (ringCatSheaf T')))
          (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (T'.over V'))))
          (SheafOfModules.overFunctor.{u+1} (ringCatSheaf T') V')).app Z) (ha' Z)) j₀ hj₀
  refine ⟨I,hH 1,?_⟩
  exact markedDualCubePasting (S[r,l,v,w,c]) (S[r',l',v',w',c']) (S[f,h,r,r',i])
    (S[φ,g,l,l',j]) (S[f,φ,v,v',s]) (S[w,w',h,g,e]) cube E E' τ
    (ringedToposDerivedPullbackSquareIso_isMonoidal φ g l l' j) a b d a' I hI u u' hu hu'

end HodgeAtoms.Stack
