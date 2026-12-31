module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The canonical map `(Y ×_S T) ×_T T' ⟶ Y ×_S T'` is an isomorphism. -/
theorem isIso_pullback_map_target {S Y T T' : Scheme.{u}} (sY : Y ⟶ S) (a : T ⟶ S) (g : T' ⟶ T)
    (a' : T' ⟶ S) (hg : g ≫ a = a') :
    IsIso (pullback.map (pullback.snd sY a) g sY a' (pullback.fst sY a) (𝟙 T') a
      pullback.condition.symm (by rw [hg, Category.id_comp])) := by
  subst hg
  have h : pullback.map (pullback.snd sY a) g sY (g ≫ a) (pullback.fst sY a) (𝟙 T') a
      pullback.condition.symm (Category.id_comp _).symm =
        (pullbackLeftPullbackSndIso sY a g).hom := by
    refine pullback.hom_ext ?_ ?_ <;> simp
  rw [h]
  infer_instance

/-- Two successive base changes of a prestable map to a fibre product `Y ×_S T`, each followed by
the canonical change of target, are the base change along the composite. -/
theorem nonempty_iso_pullback_pullback_postcomp {S Y T T' T'' : Scheme.{u}} (sY : Y ⟶ S)
    (a : T ⟶ S) (a' : T' ⟶ S) (a'' : T'' ⟶ S) (g : T' ⟶ T) (h : T'' ⟶ T') (hg : g ≫ a = a')
    (hh : h ≫ a' = a'') (m : T'' ⟶ T) (hm : h ≫ g = m) {n : ℕ}
    (Q : PrestableMap (pullback.snd sY a) n) :
    Nonempty ((((Q.pullback g).postcomp (r := pullback.snd sY a')
        (pullback.map (pullback.snd sY a) g sY a' (pullback.fst sY a) (𝟙 T') a
          pullback.condition.symm (by rw [hg, Category.id_comp])) (by simp)).pullback h).postcomp
        (r := pullback.snd sY a'')
        (pullback.map (pullback.snd sY a') h sY a'' (pullback.fst sY a') (𝟙 T'') a'
          pullback.condition.symm (by rw [hh, Category.id_comp])) (by simp) ≅
      (Q.pullback m).postcomp (r := pullback.snd sY a'')
        (pullback.map (pullback.snd sY a) m sY a'' (pullback.fst sY a) (𝟙 T'') a
          pullback.condition.symm (by rw [← hm, Category.assoc, hg, hh, Category.id_comp]))
        (by simp)) := by
  subst hg hh hm
  refine ⟨PrestableMap.isoMk (Q.curve.pullbackCompIso g h) ?_⟩
  dsimp only [PrestableMap.postcomp, PrestableMap.pullback, PointedPrestableFamily.pullback]
  refine pullback.hom_ext ?_ ?_ <;> simp

/-- Base change followed by a change of target carries isomorphic prestable maps to isomorphic
ones. -/
theorem nonempty_iso_pullback_postcomp_of_iso {S T V W : Scheme.{u}} {q : V ⟶ S} {r : W ⟶ T}
    {n : ℕ} {F G : PrestableMap q n} (e : F ≅ G) (g : T ⟶ S) (c : pullback q g ⟶ W)
    (hc : c ≫ r = pullback.snd q g) :
    Nonempty ((F.pullback g).postcomp c hc ≅ (G.pullback g).postcomp c hc) :=
  ⟨(PrestableMap.postcompFunctor c hc).mapIso ((PrestableMap.pullbackFunctor g).mapIso e)⟩

end HodgeAtoms.Stack
