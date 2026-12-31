module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open Scheme.Modules
open scoped MonObj

namespace HodgeAtoms

/-- Pulling a global section back along a composite is the composite of the
pullbacks. -/
theorem schemeAppTopCompApply {P Q R : Scheme} (f : P ⟶ Q) (g : Q ⟶ R) (s : Γ(R, ⊤)) :
    (f ≫ g).appTop s = f.appTop (g.appTop s) := rfl

/-- Pulling a global section back along an equality morphism is transport
along the equality. -/
theorem schemeAppTopEqToHomApply {A B : Scheme} (h : A = B) (s : Γ(B, ⊤)) :
    (eqToHom h).appTop s = h.symm ▸ s := by subst h; rfl

/-- Transport of global sections along two equalities is transport along
their composite. -/
theorem schemeTopCastTrans {A B C : Scheme} (h1 : A = B) (h2 : B = C) (s : Γ(A, ⊤)) :
    h2 ▸ (h1 ▸ s) = (h1.trans h2) ▸ s := by subst h1; subst h2; rfl

/-- Pulling a global section back along an equality and back along its
symmetric equality is the identity. -/
theorem schemeAppTopEqToHomSymmCancel {A B : Scheme} (h : A = B) (s : Γ(B, ⊤)) :
    (eqToHom h.symm).appTop ((eqToHom h).appTop s) = s := by
  subst h
  simp

/-- The unit law for a scalar twist of a pullback isomorphism over variable
action maps: twisting by a unit global function whose pullback along the
unit map is `1` preserves the unit law. -/
theorem scalarTwistUnitLaw {X GX : Scheme} {a q : GX ⟶ X} {u : X ⟶ GX}
    (hua : u ≫ a = 𝟙 X) (huq : u ≫ q = 𝟙 X)
    (N : X.Modules) (ψ : (pullback a).obj N ≅ (pullback q).obj N)
    (c : Γ(GX, ⊤)ˣ) (hu : u.appTop c.val = 1)
    (hunit : (pullbackId X).inv.app N ≫
      (pullbackCongr hua.symm).hom.app N ≫
      (pullbackComp u a).inv.app N ≫ (pullback u).map ψ.hom ≫
      (pullbackComp u q).hom.app N ≫ (pullbackCongr huq).hom.app N ≫
      (pullbackId X).hom.app N = 𝟙 N) :
    (pullbackId X).inv.app N ≫
      (pullbackCongr hua.symm).hom.app N ≫
      (pullbackComp u a).inv.app N ≫
      (pullback u).map (ψ ≪≫ asIso (globalSectionsSmul ((pullback q).obj N) c.val)).hom ≫
      (pullbackComp u q).hom.app N ≫ (pullbackCongr huq).hom.app N ≫
      (pullbackId X).hom.app N = 𝟙 N := by
  simp only [Iso.trans_hom, asIso_hom, Functor.map_comp,
    pullback_map_globalSectionsSmul, hu, globalSectionsSmul_one, Category.comp_id]
  exact hunit

/-- The cocycle law for a scalar twist of a pullback isomorphism over
variable action maps: twisting by a unit global function whose pullback
along the multiplication map is the product of its pullbacks along the two
factor maps preserves the cocycle law. -/
theorem scalarTwistCocycleLaw {X GX WW : Scheme} {a q : GX ⟶ X} {m b r : WW ⟶ GX}
    (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a) (hmq : m ≫ q = r ≫ q)
    (N : X.Modules) (ψ : (pullback a).obj N ≅ (pullback q).obj N)
    (c : Γ(GX, ⊤)ˣ) (hm : m.appTop c.val = r.appTop c.val * b.appTop c.val)
    (hcoc : (pullbackComp m a).inv.app N ≫ (pullback m).map ψ.hom ≫
        (pullbackComp m q).hom.app N ≫ (pullbackCongr hmq).hom.app N =
      (pullbackCongr hma).hom.app N ≫ (pullbackComp b a).inv.app N ≫
        (pullback b).map ψ.hom ≫ (pullbackComp b q).hom.app N ≫
        (pullbackCongr hbq).hom.app N ≫ (pullbackComp r a).inv.app N ≫
        (pullback r).map ψ.hom ≫ (pullbackComp r q).hom.app N) :
    (pullbackComp m a).inv.app N ≫
        (pullback m).map (ψ ≪≫ asIso (globalSectionsSmul ((pullback q).obj N) c.val)).hom ≫
        (pullbackComp m q).hom.app N ≫ (pullbackCongr hmq).hom.app N =
      (pullbackCongr hma).hom.app N ≫ (pullbackComp b a).inv.app N ≫
        (pullback b).map (ψ ≪≫ asIso (globalSectionsSmul ((pullback q).obj N) c.val)).hom ≫
        (pullbackComp b q).hom.app N ≫ (pullbackCongr hbq).hom.app N ≫
        (pullbackComp r a).inv.app N ≫
        (pullback r).map (ψ ≪≫ asIso (globalSectionsSmul ((pullback q).obj N) c.val)).hom ≫
        (pullbackComp r q).hom.app N := by
  simp only [Iso.trans_hom, asIso_hom, Functor.map_comp,
    pullback_map_globalSectionsSmul, Category.assoc]
  rw [globalSectionsSmul_naturality, globalSectionsSmul_naturality,
    globalSectionsSmul_naturality]
  rw [hm, mul_comm (r.appTop c.val) (b.appTop c.val)]
  simp only [Category.assoc, ← globalSectionsSmul_mul]
  have hfin := congrArg (· ≫ globalSectionsSmul ((pullback (r ≫ q)).obj N)
    (b.appTop c.val * r.appTop c.val)) hcoc
  simpa only [Category.assoc] using hfin

/-- Rank-one torus characters on an open add: the character of weight
`b + c` is the product of the characters of weights `b` and `c`. -/
theorem rankOneTorusCharacterOnOpen_add {R : Type} [CommRing R] {P : Scheme}
    (g : P ⟶ (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left) (U : P.Opens)
    (b c : ℤ) :
    rankOneTorusCharacterOnOpen g U (b + c) =
      rankOneTorusCharacterOnOpen g U b * rankOneTorusCharacterOnOpen g U c := by
  have hcast {S T : Scheme} (h : S = T) (x y : Γ(S, ⊤)) :
      (h ▸ x : Γ(T, ⊤)) * (h ▸ y : Γ(T, ⊤)) = h ▸ (x * y : Γ(S, ⊤)) := by
    subst h; rfl
  have hsingle : (MonoidAlgebra.single
        (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (b + c))) (1 : R) :
      MonoidAlgebra R (Multiplicative (Fin 1 →₀ ℤ))) =
      MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) (1 : R) *
        MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) c)) (1 : R) := by
    rw [Finsupp.single_add, ofAdd_add, MonoidAlgebra.single_mul_single, mul_one]
  dsimp [rankOneTorusCharacterOnOpen]
  rw [hsingle, map_mul, ← hcast, map_mul, map_mul]

/-- A rank-one torus character pulled back along a composite is the pullback
of the character along the second factor. -/
theorem rankOneTorusCharacterOnOpen_comp {R : Type} [CommRing R] {P Q : Scheme}
    (f : P ⟶ Q)
    (g : Q ⟶ (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left)
    (U : P.Opens) (b : ℤ) :
    rankOneTorusCharacterOnOpen (f ≫ g) U b =
      P.presheaf.map U.leTop.op (f.appTop (rankOneTorusCharacterOnOpen g ⊤ b)) := by
  dsimp only [rankOneTorusCharacterOnOpen]
  rw [schemeAppTopCompApply]
  have hmap : ∀ s : Γ(Q, ⊤),
      Q.presheaf.map (TopologicalSpace.Opens.leTop ⊤).op s = s := by
    intro s
    show Q.presheaf.map (𝟙 (Opposite.op ⊤)) s = s
    simp
  rw [hmap]

end HodgeAtoms
